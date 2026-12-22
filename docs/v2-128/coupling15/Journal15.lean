import Pool15
noncomputable section
namespace V2.Coupling.Fifteen.Pool
open Aeneas Aeneas.Std Sound.RO Sound.RO.Exchange Refine Settlement History Fourteen
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10
open V2.Campaign.Meter
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

-- A returned syscall records both the slices and the digest bytes.
def observed (r : Parts × Block) := (keyBytes r.1,Refine.value r.2)
def log (rs : Reads) : Trace := rs.reverse.map observed
def keysOf (rs : Reads) := (rs.map Prod.fst).map keyBytes
def supplied (rs : Reads) := ∀ r ∈ rs,
  hash r.1 = .ok r.2 ∨ AspisV2.r1_pool_adapter_w24.sol_hash r.1 = .ok r.2

variable (H : MultiRho3.Hash) (sha : SHA (block ∘ H)) (spec : agrees H)

include sha spec in
theorem answers {rs : Reads} (calls : supplied rs) :
    faithful H rs ∧ log rs = events H (keysOf rs) := by
  have same : faithful H rs := by
    intro r m
    rcases calls r m with h|h
    · exact Result.ok_injective (h.symm.trans (spec r.1))
    · exact Result.ok_injective (h.symm.trans (sha r.1))
  refine ⟨same,?_⟩
  simp only [log,events,keysOf,← List.map_reverse,List.map_map]
  apply List.map_congr_left
  intro r m
  have v := same r (List.mem_reverse.mp m)
  exact Prod.ext rfl (by simp only [observed,v,Function.comp_def]; exact roundtrip _)

-- A failed call can stop before dispatch, inside the verifier, or after
-- either binding. Successful calls have an actual translated invocation.
inductive Aborted : Reads → Prop where
  | begin : Aborted []
  | delivery (a) : Aborted [a]
  | marker (a b) : Aborted [a,b]
  | inside (a b) (p : V2.Campaign.Meter.Prefix) : Aborted (a::b::p.reads)
  | after (a b) (c : Settlement.Call) (l post : Reads) :
      Trail (program c) l (some (.Ok ())) → post.length ≤ 2 → Aborted (a::b::(l ++ post))

theorem aborted {rs : Reads} (h : Aborted rs) : rs.length ≤ 1373 := by
  cases h with
  | begin => decide
  | delivery => simp
  | marker => simp
  | inside a b p =>
    have := prefix_bound p.run
    rw [List.length_cons,List.length_cons]
    omega
  | after a b c l post run short =>
    have := prefix_bound run
    rw [List.length_cons,List.length_cons,List.length_append]
    omega

include sha in
theorem returned {α : Type} {prog : Program α} {l o}
    (run : Trail prog l o) (same : faithful H l) :
    ∀ a, o = some a → Executes prog (History.requests l) (.ok a) := by
  induction run with
  | stop | left | cut => intros; contradiction
  | silent => rintro _ ⟨⟩; exact .silent ok_not_div
  | hash p b =>
    rintro _ ⟨⟩
    obtain ⟨v,hv,eq⟩ := V2.Prover8.Term.bind_result (sha p)
    exact .digest hv (eq.trans (congrArg Result.ok (same (p,b) (.head _)).symm))
  | seq _ _ first second =>
    rw [faithful,List.forall_mem_append] at same
    rw [History.requests,List.map_append]
    exact fun a eq => .seq (first same.1 _ rfl) (second same.2 a eq)
  | done _ ih =>
    rintro _ ⟨⟩
    exact .done (ih same _ rfl)
  | cont _ _ first second =>
    rw [faithful,List.forall_mem_append] at same
    rw [History.requests,List.map_append]
    exact fun a eq => .cont (first same.1 _ rfl) (second same.2 a eq)

include sha spec in
theorem success {c : Settlement.Call} {l : Reads}
    (t : Trail (program c) l (some (.Ok ()))) (calls : supplied l) :
    Settlement.actual c = .ok (.Ok ()) ∧ keysOf l = Settlement.keys H c := by
  have run := returned H sha t (answers H sha spec calls).1 _ rfl
  have eq := (operational (program c) _ sha (keysOf l) _).mp ⟨_,run,rfl⟩
  rw [program,obs_verify_unobserved_with_slices,Observed.back_verify_unobserved_with_slices] at eq
  exact ⟨eq.1,eq.2.2.symm⟩

structure Complete (q : Query) where
  a : Parts × Block
  b : Parts × Block
  c : Compose.Call
  d : Parts × Block
  f : Parts × Block
  reads : Reads
  invoke : Compose.Invoked q c
  trail : Trail (program (inner c)) reads (some (.Ok ()))

def Complete.raw {q} (t : Complete q) := t.a :: t.b :: (t.reads ++ [t.d,t.f])

include sha spec in
theorem complete {q} (t : Complete q) (calls : supplied t.raw) :
    responds H q t.c ∧ keysOf t.raw =
      [keyBytes t.a.1,keyBytes t.b.1] ++ Settlement.keys H (inner t.c) ++
      [keyBytes t.d.1,keyBytes t.f.1] ∧ t.raw.length ≤ 1373 := by
  have sub : supplied t.reads := fun r m => calls r
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
  have hit : Settlement.actual (inner t.c) = .ok (.Ok ()) := (success H sha spec t.trail sub).1
  have live : Settlement.actual (inner t.c) ≠ .div := by rw [hit]; exact ok_not_div
  have h := interrupted H sha (inner t.c) t.trail (answers H sha spec sub).1
  obtain ⟨ps,run,eq⟩ := (hostCalls H (inner t.c) sha live _).mpr rfl
  rw [hit] at run
  refine ⟨⟨t.invoke,hit,ps,run,eq⟩,?_,?_⟩
  · rw [← ((h.2 live).2 _ rfl).1]
    simp only [keysOf,Complete.raw,History.requests,List.map_cons,List.map_append,
      List.map_nil,List.cons_append,List.nil_append]
  · have := h.1
    simp only [Complete.raw,List.length_cons,List.length_append,List.length_nil]
    omega

-- The list of failed invocations belongs to the pre-rollback runtime,
-- independently of which account writes survive.
inductive Rows (p sys : PK) (v : Vault) (cb : PoolCellBytes24) (cl : PoolCellLamports24) :
    Funds5P.State → Funds5P.State → List Funds10.Event → Reads → ℕ → Prop where
  | nil (s) : Rows p sys v cb cl s s [] [] 0
  | spend {s t u q es rs m} (a : Complete q) : processAtW24 p v cb cl s t (.spend q) →
      Rows p sys v cb cl t u es rs m →
      Rows p sys v cb cl s u (.spend q :: es) (a.raw ++ rs) (m+1)
  | other {s t u e es rs m} : Funds10.queries e = [] → processAtW24 p v cb cl s t e →
      Rows p sys v cb cl t u es rs m → Rows p sys v cb cl s u (e::es) rs m
  | fees {s t u es rs m} : PreprocessFeePayerOwnerRow24 sys s t →
      (v.native = true → (s v.key).copied_owner ≠ sys) → Rows p sys v cb cl t u es rs m →
      Rows p sys v cb cl s u es rs m
  | rollback {s t u es rs m} (xs : List Reads) : (∀ l ∈ xs, Aborted l) →
      FailedTransactionRollbackRow24 sys s t →
      (v.native = true → (s v.key).copied_owner ≠ sys) → Rows p sys v cb cl t u es rs m →
      Rows p sys v cb cl s u es (xs.flatten ++ rs) (xs.length + m)

variable {p sys : PK} {v : Vault} {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  {rb : PoolRefBytes24} {s t : Funds5P.State} {es : List Funds10.Event} {rs : Reads} {m : ℕ}

theorem eraseRows (run : Rows p sys v cb cl s t es rs m) :
    HistoryW24 p sys v cb cl s t es ∧ rs.length ≤ 1373*m := by
  induction run with
  | nil => exact ⟨.nil _,le_refl _⟩
  | spend a step _ ih =>
    refine ⟨.root step ih.1,?_⟩
    have := prefix_bound a.trail
    have := ih.2
    simp only [Complete.raw,List.length_append,List.length_cons,List.length_nil]
    omega
  | other _ step _ ih => exact ⟨.root step ih.1,ih.2⟩
  | fees step own _ ih => exact ⟨.fees step own ih.1,ih.2⟩
  | rollback xs failed step own _ ih =>
    have total : xs.flatten.length ≤ 1373 * xs.length := by
      induction xs with
      | nil => simp
      | cons x xs rec =>
        rw [List.forall_mem_cons] at failed
        have := aborted failed.1
        have := rec failed.2
        rw [List.flatten_cons,List.length_append,List.length_cons]
        omega
    refine ⟨.rollback step own ih.1,?_⟩
    rw [List.length_append,Nat.mul_add]
    exact Nat.add_le_add total ih.2

include sha spec in
theorem journal (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : Rows p sys v cb cl s t es rs m) (calls : supplied rs)
    (z : Trace) (ok : Consistent (block ∘ H) z) :
    FundsW24 p v s t es ∧ log rs = events H (keysOf rs) ∧
    Consistent (block ∘ H) (log rs ++ z) ∧ (log rs ++ z).length ≤ z.length + 1373*m := by
  obtain ⟨state,cost⟩ := eraseRows run
  have eq := (answers H sha spec calls).2
  refine ⟨funds_pin5_w24 sdk state,eq,?_,?_⟩
  · rw [eq]; exact Settlement.extend H _ z ok
  · simp only [log,List.length_append,List.length_map,List.length_reverse]
    omega
#print axioms answers
#print axioms aborted
#print axioms returned
#print axioms success
#print axioms complete
#print axioms eraseRows
#print axioms journal
end V2.Coupling.Fifteen.Pool
