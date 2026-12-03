import AspisRRRealDelivered
import AspisRRRealStatement

/-! Generic real-run delivered-statement alignment (`hRealAligned`), importing
only `AspisRRRealDelivered` and `AspisRRRealStatement` (no own-proof module). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.MultiRplTr

open Classical
open HonestCall HonestCall.Rev2
open AspisRR.RealDelivered AspisRR.RealStatement

section GenericRealAlign

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

def RealCodeAlignedR
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample) : Prop :=
  ∀ (i : Nat) (c : Ctx) (r : Request) (x : Public) (w : Witness)
    (sample : Sample) (st : Store) (seed : Seed) (H : Q → A) (pub : Publication) (st' : Store),
    ((HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (.code i) (P.code i c r x w sample st seed)).run H).1 = (some pub, st') →
    P.publicationStatement pub = x

private theorem trace_run_bind {R S : Type} (H : Q → A)
    (t : Trace Public Request Publication Q A Ctx R)
    (f : R → Trace Public Request Publication Q A Ctx S) :
    (t.bind f).run H =
      let z := t.run H
      let w := (f z.1).run H
      (w.1, z.2 ++ w.2) := by
  induction t with
  | done r => rfl
  | read o q next ih => simp only [Trace.bind, Trace.run, ih, List.cons_append]
  | mark e next ih => simp only [Trace.bind, Trace.run, ih, List.cons_append]

private theorem deliveredBook_append
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (l1 l2 : List (Entry Public Request Publication Q A Ctx)) :
    deliveredBook P V (visible (l1 ++ l2)) =
      deliveredBook P V (visible l1) ++ deliveredBook P V (visible l2) := by
  unfold visible deliveredBook; rw [List.filterMap_append, List.filterMap_append]

private theorem honestBook_append
    (V : PublicParser Public Statement Nullifier)
    (l1 l2 : List (Entry Public Request Publication Q A Ctx)) :
    honestBook V (l1 ++ l2) = honestBook V l1 ++ honestBook V l2 := by
  unfold honestBook honestStatements; rw [List.filterMap_append, List.filterMap_append]

private theorem deliveredBook_cons_read
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (o : Origin) (q : Q) (a : A) (l : List (Entry Public Request Publication Q A Ctx)) :
    deliveredBook P V (visible (Entry.read o q a :: l)) = deliveredBook P V (visible l) := by
  cases o <;> rfl

private theorem honestBook_cons_read
    (V : PublicParser Public Statement Nullifier)
    (o : Origin) (q : Q) (a : A) (l : List (Entry Public Request Publication Q A Ctx)) :
    honestBook V (Entry.read o q a :: l) = honestBook V l := rfl

private theorem deliveredBook_lift_empty {R : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (H : Q → A) (o : Origin) (p : Program Q A R) :
    deliveredBook P V (visible ((HonestCall.lift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) o p).run H).2) = [] := by
  induction p with
  | done r => rfl
  | ask q next ih => simp only [HonestCall.lift, Trace.run, deliveredBook_cons_read]; exact ih (H q)

private theorem deliveredBook_external_empty {R : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (H : Q → A) (o : Origin) (p : Program Q A R) (st : Store) (ss : SimStore) :
    deliveredBook P V (visible ((external P o p st ss).run H).2) = [] := by
  induction p generalizing st ss with
  | done r => rfl
  | ask q next ih =>
    simp only [external, Trace.run, deliveredBook_cons_read]
    exact ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss)

private theorem game_real_deliveredAlignedR
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (V : PublicParser Public Statement Nullifier)
    (hCode : RealCodeAlignedR P)
    (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      DeliveredAligned P V ((game P E .real d C c st ss i j o).run d.oracle).2 := by
  induction C with
  | stop b =>
    intro c st ss i j o u hu; simp [game, Trace.run, visible, deliveredBook] at hu
  | ask q next ih =>
    intro c st ss i j o u hu
    simp only [game, Trace.run, deliveredBook_cons_read] at hu
    simp only [game, Trace.run, honestBook_cons_read]
    exact ih (d.oracle q) c (P.observeRead q (d.oracle q) st) (P.simObserveRead q (d.oracle q) ss) i j o u hu
  | call r deliver next ih =>
    intro c st ss i j o u hu
    simp only [game, trace_run_bind] at hu ⊢
    rw [deliveredBook_append] at hu
    rw [honestBook_append]
    set x := P.publicOf d.family c r
    by_cases hall : P.allowed c r
    · have hdec : @decide (P.allowed c r) (P.allowedDecidable c r) = true :=
        @decide_eq_true _ (P.allowedDecidable c r) hall
      have hcc_eq : checkedCall P .real d i c r st ss =
          .mark (.request i r x) (.mark (.checked i x true)
            ((phaseCall (P.honest d.family) (.sampler i) (.code i) i c r x st
              (d.samplerCoins i) (d.codeCoins i)).bind (fun z => .done (z.1, z.2, ss)))) := by
        simp [checkedCall, x, hdec]
      rw [hcc_eq] at hu ⊢
      simp only [Trace.run, trace_run_bind, phaseCall, Provider.honest] at hu ⊢
      set zS := (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) (.sampler i) (P.sampler i c r x st (d.samplerCoins i))).run d.oracle
      set zC := (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) (.code i) (P.code i c r x (P.witnessFor d.family c r) zS.1.1 zS.1.2 (d.codeCoins i))).run d.oracle
      have hcc_deliv :
          deliveredBook P V (visible
            (Entry.event (Event.request i r x) ::
             Entry.event (Event.checked i x true) ::
             ((Entry.event (Event.samplerStarts i) ::
               (zS.2 ++ (Entry.event (Event.codeStarts i) :: zC.2))) ++ []))) = [] := by
        simp only [List.append_nil]
        change deliveredBook P V (visible (Entry.event (Event.checked i x true) ::
          (Entry.event (Event.samplerStarts i) ::
            (zS.2 ++ (Entry.event (Event.codeStarts i) :: zC.2))))) = []
        change deliveredBook P V (visible
          (zS.2 ++ (Entry.event (Event.codeStarts i) :: zC.2))) = []
        rw [deliveredBook_append, deliveredBook_lift_empty]
        change deliveredBook P V (visible zC.2) = []
        exact deliveredBook_lift_empty P V d.oracle (.code i) _
      rw [hcc_deliv, List.nil_append] at hu
      cases deliver with
      | false =>
        change u ∈ deliveredBook P V (visible ((game P E .real d (next none) c zC.1.2 ss (i + 1) j o).run d.oracle).2) at hu
        exact List.mem_append_right _ (ih none c zC.1.2 ss (i + 1) j o u hu)
      | true =>
        cases hrep : zC.1.1 with
        | none =>
          rw [hrep] at hu
          change u ∈ deliveredBook P V (visible ((game P E .real d (next (some none)) c zC.1.2 ss (i + 1) j o).run d.oracle).2) at hu
          exact List.mem_append_right _ (ih (some none) c zC.1.2 ss (i + 1) j o u hu)
        | some pub =>
          rw [hrep] at hu
          have hstmt : P.publicationStatement pub = x :=
            hCode i c r x (P.witnessFor d.family c r) zS.1.1 zS.1.2 (d.codeCoins i) d.oracle pub zC.1.2 (Prod.ext hrep rfl)
          have hu' : V.parse x = some u ∨
              u ∈ deliveredBook P V (visible ((game P E .real d (next (some (some pub))) c zC.1.2 ss (i + 1) j o).run d.oracle).2) := by
            change u ∈ (match V.parse (P.publicationStatement pub) with
              | none => deliveredBook P V (visible ((game P E .real d (next (some (some pub))) c zC.1.2 ss (i + 1) j o).run d.oracle).2)
              | some s => s :: deliveredBook P V (visible ((game P E .real d (next (some (some pub))) c zC.1.2 ss (i + 1) j o).run d.oracle).2)) at hu
            rw [hstmt] at hu
            cases hpx : V.parse x with
            | none => rw [hpx] at hu; exact Or.inr hu
            | some s =>
              rw [hpx] at hu
              rcases List.mem_cons.mp hu with rfl | hmem
              · exact Or.inl rfl
              · exact Or.inr hmem
          rcases hu' with hpx | hmem
          · apply List.mem_append_left
            change u ∈ honestBook V (Entry.event (Event.checked i x true) :: _)
            unfold honestBook honestStatements
            simp only [List.filterMap_cons, hpx, List.mem_cons, true_or]
          · apply List.mem_append_right
            change u ∈ honestBook V ((game P E .real d (next (some (some pub))) c zC.1.2 ss (i + 1) j o).run d.oracle).2
            exact ih (some (some pub)) c zC.1.2 ss (i + 1) j o u hmem
    · have hdec : @decide (P.allowed c r) (P.allowedDecidable c r) = false :=
        @decide_eq_false _ (P.allowedDecidable c r) hall
      have hcc_eq : checkedCall P .real d i c r st ss =
          .mark (.request i r x) (.mark (.checked i x false) (.done (none, st, ss))) := by
        simp [checkedCall, x, hdec]
      rw [hcc_eq] at hu ⊢
      simp only [Trace.run] at hu ⊢
      change u ∈ [] ++ deliveredBook P V (visible (Entry.event (Event.replyReturned i none deliver) ::
        ((game P E .real d (next (if deliver then some none else none)) c st ss (i + 1) j o).run d.oracle).2)) at hu
      rw [List.nil_append] at hu
      have hu' : u ∈ deliveredBook P V (visible
          ((game P E .real d (next (if deliver then some none else none)) c st ss (i + 1) j o).run d.oracle).2) := by
        cases deliver <;> exact hu
      exact List.mem_append_right _ (ih (if deliver then some none else none) c st ss (i + 1) j o u hu')
  | prove x w next ih =>
    intro c st ss i j o u hu
    simp only [game, trace_run_bind, Trace.run] at hu ⊢
    rw [deliveredBook_append, deliveredBook_external_empty, List.nil_append] at hu
    rw [honestBook_append]
    change u ∈ deliveredBook P V (visible ((game P E .real d (next _) c _ _ i j (o + 1)).run d.oracle).2) at hu
    exact List.mem_append_right _ (ih _ c _ _ i j (o + 1) u hu)
  | submit code next ih =>
    intro c st ss i j o u hu
    simp only [game, trace_run_bind, Trace.run] at hu ⊢
    rw [deliveredBook_append, deliveredBook_external_empty, List.nil_append,
        deliveredBook_append, deliveredBook_external_empty, List.nil_append] at hu
    rw [honestBook_append, honestBook_append]
    change u ∈ deliveredBook P V (visible ((game P E .real d (next _) c _ _ i (j + 1) o).run d.oracle).2) at hu
    exact List.mem_append_right _ (List.mem_append_right _ (ih _ c _ _ i (j + 1) o u hu))
  | advance proposed next ih =>
    intro c st ss i j o u hu
    simp only [game, Trace.run] at hu ⊢
    change u ∈ deliveredBook P V (visible ((game P E .real d next (E.contextStep c proposed) st ss i j o).run d.oracle).2) at hu
    exact ih (E.contextStep c proposed) st ss i j o u hu

theorem realLog_deliveredAlignedR
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    [DecidableEq Q]
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (V : PublicParser Public Statement Nullifier)
    (ctx : Ctx)
    (hCode : RealCodeAlignedR RP.base)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    DeliveredAligned RP.base V (realLog RP E ctx C d) :=
  game_real_deliveredAlignedR RP.base E V hCode d C ctx RP.base.initial RP.base.simInitial 0 0 0

end GenericRealAlign
end ManySpend.MultiRplTr
end
