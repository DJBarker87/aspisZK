import AspisRRPageOut3RecordsOK

/-!
# AspisRRPageOut3Addrs: `addrs (campOrigins ..) = addrs (camp ..)`

Path-correlated equality of the address sets of the origin-tagged campaign `campOrigins` and the
plain campaign `camp` over `eraseAdv A`.  The two programs ask the same queries in the same
order for the same answers (the log argument `L` along a path is the same), so the sets agree
although the programs have different nesting.  Pure program algebra: no oracle law, no
probability, no new hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace AspisRRPageOut3Addrs

open Classical
open AspisRR.RealKSBridge
open AspisRR.RoundKSC2 (OriginProgram OriginAdv eraseAdv eraseOrigin recordOrigin campOrigins)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)

local notation "pbind" => AspisV8R19.OracleProgramOps.bind
local notation "PA" => AspisV8R19.MemoizedProgramLaw.Program.ask
local notation "PD" => AspisV8R19.MemoizedProgramLaw.Program.done

theorem bind_bind_lprog {O1 O2 O3 : Type} (p : LProgram Bytes State O1)
    (f : O1 → LProgram Bytes State O2) (g : O2 → LProgram Bytes State O3) :
    pbind (pbind p f) g = pbind p (fun x => pbind (f x) g) := by
  induction p with
  | done x => rfl
  | ask q next ih =>
    change PA q (fun a => pbind (pbind (next a) f) g) =
      PA q (fun a => pbind (next a) (fun x => pbind (f x) g))
    congr 1; funext a; exact ih a

theorem addrs_ask_congr {O1 O2 : Type} (q : Bytes) (n1 : State → LProgram Bytes State O1)
    (n2 : State → LProgram Bytes State O2) (h : ∀ a, addrs (n1 a) = addrs (n2 a)) :
    addrs (PA q n1) = addrs (PA q n2) := by
  rw [addrs_ask, addrs_ask]
  have hu : Finset.univ.biUnion (fun a => addrs (n1 a)) = Finset.univ.biUnion (fun a => addrs (n2 a)) :=
    Finset.biUnion_congr rfl (fun a _ => h a)
  rw [hu]

theorem addrs_bind_eq {O1 O2 O3 : Type} (p : LProgram Bytes State O1)
    (k1 : O1 → LProgram Bytes State O2) (k2 : O1 → LProgram Bytes State O3)
    (hk : ∀ x, addrs (k1 x) = addrs (k2 x)) :
    addrs (pbind p k1) = addrs (pbind p k2) := by
  induction p with
  | done x => exact hk x
  | ask q next ih => exact addrs_ask_congr q _ _ ih

theorem addrs_bind_done {O1 O2 : Type} (X : LProgram Bytes State O1) (g : O1 → O2) :
    addrs (pbind X (fun r => PD (g r))) = addrs X := by
  induction X with
  | done x => rfl
  | ask q next ih => exact addrs_ask_congr q _ _ ih

theorem record_bind_eq {O1 O2 O3 : Type} (p : LProgram Bytes State O1)
    (f : O1 → LProgram Bytes State O2) (K : List (Bytes × State) × O2 → LProgram Bytes State O3) :
    pbind (AspisR1.OracleProgramRecording.record (pbind p f)) K =
      pbind (AspisR1.OracleProgramRecording.record p) (fun v1 =>
        pbind (AspisR1.OracleProgramRecording.record (f v1.2)) (fun v2 => K (v1.1 ++ v2.1, v2.2))) := by
  induction p generalizing K with
  | done o => rfl
  | ask q next ih =>
    have e1 : pbind (AspisR1.OracleProgramRecording.record (pbind (PA q next) f)) K =
        PA q (fun x => pbind (AspisR1.OracleProgramRecording.record (pbind (next x) f))
          (fun w => K ((q, x) :: w.1, w.2))) := by
      show pbind (AspisR1.OracleProgramRecording.record (PA q (fun x => pbind (next x) f))) K = _
      rw [AspisR1.OracleProgramRecording.record, AspisV8R19.OracleProgramOps.bind]
      congr 1; funext x; exact bind_bind_lprog _ _ _
    have e2 : pbind (AspisR1.OracleProgramRecording.record (PA q next)) (fun v1 =>
          pbind (AspisR1.OracleProgramRecording.record (f v1.2)) (fun v2 => K (v1.1 ++ v2.1, v2.2))) =
        PA q (fun x => pbind (AspisR1.OracleProgramRecording.record (next x)) (fun v1 =>
          pbind (AspisR1.OracleProgramRecording.record (f v1.2))
            (fun v2 => K (((q, x) :: v1.1) ++ v2.1, v2.2)))) := by
      rw [AspisR1.OracleProgramRecording.record, AspisV8R19.OracleProgramOps.bind]
      congr 1; funext x; exact bind_bind_lprog _ _ _
    rw [e1, e2]
    congr 1; funext x
    exact ih x (fun w => K ((q, x) :: w.1, w.2))

theorem record_original (D : AspisR1.LiteralByteProtocol.Decoder)
    (d : AspisR1.OraclePortStoredExperimentC4.Decision)
    (P : LProgram Bytes State Input) {O : Type}
    (K : List (Bytes × State) × (Input × Bool) → LProgram Bytes State O) :
    pbind (AspisR1.OracleProgramRecording.record (AspisR33.HitMass.original D d P)) K =
      pbind (AspisR1.OracleProgramRecording.record P) (fun v1 =>
        pbind (AspisR1.OracleProgramRecording.record (AspisR33.HitMass.verifier D d v1.2))
          (fun w => K (v1.1 ++ (w.1 ++ []), (v1.2, w.2)))) := by
  unfold AspisR33.HitMass.original
  rw [record_bind_eq]
  congr 1; funext v1
  rw [record_bind_eq]
  rfl

theorem addrs_bind_recordOrigin {O1 O2 O3 : Type}
    (p : OriginProgram O1) (k1 : O1 × List AspisRR.RoundKSC1.Tagged → LProgram Bytes State O2)
    (k2 : List (Bytes × State) × O1 → LProgram Bytes State O3)
    (hk : ∀ x seg, addrs (k1 (x, seg)) = addrs (k2 (seg.map Prod.snd, x))) :
    addrs (pbind (recordOrigin p) k1) =
      addrs (pbind (AspisR1.OracleProgramRecording.record (eraseOrigin p)) k2) := by
  induction p generalizing k1 k2 with
  | done x => exact hk x []
  | ask q next ih =>
    have e1 : pbind (recordOrigin (.ask q next)) k1 =
        PA q (fun v => pbind (recordOrigin (next v)) (fun x => k1 (x.1, (true, (q, v)) :: x.2))) := by
      rw [recordOrigin, AspisV8R19.OracleProgramOps.bind]
      congr 1; funext v; exact bind_bind_lprog _ _ _
    have e2 : pbind (AspisR1.OracleProgramRecording.record (eraseOrigin (.ask q next))) k2 =
        PA q (fun v => pbind (AspisR1.OracleProgramRecording.record (eraseOrigin (next v)))
          (fun w => k2 ((q, v) :: w.1, w.2))) := by
      rw [eraseOrigin, AspisR1.OracleProgramRecording.record, AspisV8R19.OracleProgramOps.bind]
      congr 1; funext v; exact bind_bind_lprog _ _ _
    rw [e1, e2]
    exact addrs_ask_congr q _ _ (fun v =>
      ih v (fun x => k1 (x.1, (true, (q, v)) :: x.2)) (fun w => k2 ((q, v) :: w.1, w.2))
        (fun x seg => hk x ((true, (q, v)) :: seg)))
  | honest q next ih =>
    have e1 : pbind (recordOrigin (.honest q next)) k1 =
        PA q (fun v => pbind (recordOrigin (next v)) (fun x => k1 (x.1, (false, (q, v)) :: x.2))) := by
      rw [recordOrigin, AspisV8R19.OracleProgramOps.bind]
      congr 1; funext v; exact bind_bind_lprog _ _ _
    have e2 : pbind (AspisR1.OracleProgramRecording.record (eraseOrigin (.honest q next))) k2 =
        PA q (fun v => pbind (AspisR1.OracleProgramRecording.record (eraseOrigin (next v)))
          (fun w => k2 ((q, v) :: w.1, w.2))) := by
      rw [eraseOrigin, AspisR1.OracleProgramRecording.record, AspisV8R19.OracleProgramOps.bind]
      congr 1; funext v; exact bind_bind_lprog _ _ _
    rw [e1, e2]
    exact addrs_ask_congr q _ _ (fun v =>
      ih v (fun x => k1 (x.1, (false, (q, v)) :: x.2)) (fun w => k2 ((q, v) :: w.1, w.2))
        (fun x seg => hk x ((false, (q, v)) :: seg)))

theorem addrs_campOrigins_eq_camp (D : AspisR1.LiteralByteProtocol.Decoder)
    (A : OriginAdv) :
    ∀ (k : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)),
      addrs (campOrigins D A k L h) = addrs (AspisRR.RoundKS2.camp D dsep (eraseAdv A) k L h)
  | 0, _, _ => rfl
  | k + 1, L, h => by
    have ihk := addrs_campOrigins_eq_camp D A k
    unfold campOrigins AspisRR.RoundKS2.camp
    rw [record_original]
    apply addrs_bind_recordOrigin
    intro x seg
    apply addrs_bind_eq
    intro w
    rw [addrs_bind_done, addrs_bind_done, List.append_nil]
    exact ihk _ _

end AspisRRPageOut3Addrs

#check @AspisRRPageOut3Addrs.addrs_campOrigins_eq_camp
#print axioms AspisRRPageOut3Addrs.addrs_campOrigins_eq_camp
end
