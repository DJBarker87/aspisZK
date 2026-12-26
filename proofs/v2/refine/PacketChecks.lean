import ReadReservations
import model.Bridge.Terminal

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open V2.Sound.IOP
set_option maxRecDepth 4096
variable (D : Geometry M F G) (layout : Layout M F G Bytes)
    (pay : Payment.Public) (a : Packet D)
local notation "air" => Payment.Pin3.completeAir pay.toStatement D
local notation "T" => messages D layout a
local notation "m" => Record.excluded

structure Endpoints : Prop where
  payment : IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
    (a.w .masked) (T).total 10 = terminal D air m a.w (T).answers
  outside : let o := points D m a.w
            o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2
  lines : (residual D m a.w (left D m T a.w)).eval (rho D m a.w) = 0
  product : IOP.Sequential.running (fun j : Fin 6 => quad (a.body .finalRounds j.val))
    (lastPoint D m a.w) (startLast D a) 6 =
    (air).finalEval (T).final (lastPoint D m a.w) *
    (air).finalEval (lastWeight D air m a.w) (lastPoint D m a.w)

theorem packet_accept (four : (4 : G) ≠ 0) (checks : Endpoints D layout pay a)
    (u : readG (a.body .finalBatch 0) 0 = secondOut D m T a.w)
    (v : readG (a.body .finalBatch 0) 1 = queryClaim D m T a.w) :
    Accept D air m (fill layout T a.leaves) a.w := by
  change Accept D air m T a.w
  refine ⟨?_,checks.outside,fourth four _ _,fourth four _ _,checks.lines,?_⟩
  · rw [← checks.payment]
    exact semantic D layout a
  · rw [← checks.product]
    exact certificate D layout a u v

def packet (t : Trace) (r : Attempt D Q) : Packet D := ⟨bodies t r.script,r.leaves,r.w⟩

/-- PIN-3 analogue of `Online.accepted`, parameterized by `Payment.Pin3.completeAir`. -/
def Pin3OnlineAccepted (e : Fin orderF ≃ F) (D : Geometry M F G)
    (packing : Packing (v2 e) (Game D m)) (layout : Layout M F G Bytes)
    (t : Exchange.Trace) {l : List (Fin Q)} (log : Recorded t e l)
    (success : ∀ i, (Online.readCoins e D packing t log i).isSome)
    (leaves : Leaves Bytes) (p : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops) : Prop :=
  let r := Online.attempt e D packing t log success leaves
  let c := Sequential.claim D layout t r
  parseProof t (script log) x claims stops (publicBytes p env) ≠ none ∧
  (∃ perm c₁ c₂ v, Run.Nodes D t r x perm c₁ c₂ v) ∧
  readG claims 0 = secondOut D m c.messages r.w ∧
  readG claims 1 = queryClaim D m c.messages r.w ∧
  Accept D (Payment.Pin3.completeAir p.toStatement D) m (fill layout c.messages leaves) r.w

theorem accept_online (four : (4 : G) ≠ 0)
    (packing : Packing (v2 e) (Game D m)) (log : Recorded t e l)
    (success : ∀ i, (Online.readCoins e D packing t log i).isSome)
    (leaves : Leaves Bytes) (env : Envelope) (x claims : Bytes) (stops : Stops) (z : Digest)
    (ok : parseProof t (script log) x claims stops (publicBytes pay env) = some z) :
    let r := Online.attempt e D packing t log success leaves
    let b := packet D t r
    (∃ perm c₁ c₂ v, Run.Nodes D t r x perm c₁ c₂ v) →
    Endpoints D layout pay b →
    readG claims 0 = secondOut D m (messages D layout b) b.w →
    readG claims 1 = queryClaim D m (messages D layout b) b.w →
    Pin3OnlineAccepted e D packing layout t log success leaves pay env x claims stops := by
  intro r b nodes checks u v
  refine ⟨by rw [ok]; simp,nodes,u,v,packet_accept D layout pay b four checks ?_ ?_⟩
  all_goals
    have same : b.body .finalBatch 0 = claims := claimBytes _ _ _ _ _ _ _ ok
    rw [same]
    assumption

#print axioms packet_accept
#print axioms accept_online
end
end V2.Refine.OnlineProof
