import F2AverageFibres

/-! Replay just the public replies in order against the real KDF.
The list includes failed requests and repeated requests. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1 F2WitnessIdeal IdealKeyRecovery F2Reduction
open AspisR1.SpendRelation (Wspend)

variable {A Q T J : Type}
abbrev Replies := List (Option AspisRR.Public)

def replies (O : Q → Option AspisRR.Public) : Inter Q AspisRR.Public J → Replies
  | .done _ => []
  | .kdf q k => replies O (k (realKDF q))
  | .pub q k => O q :: replies O (k (O q))

def replay : Inter Q AspisRR.Public J → Replies → J × List AspisRR.Public
  | .done j,_ => (j,[])
  | .kdf q k,t => replay (k (realKDF q)) t
  | .pub _ k,t =>
    let r := t.headD none
    let z := replay (k r) t.tail
    (z.1,r.toList ++ z.2)

theorem replay_exact (O : Q → Option AspisRR.Public) (p : Inter Q AspisRR.Public J) :
    replay p (replies O p) = p.eval O realKDF := by
  induction p with
  | done => rfl
  | kdf q k ih => exact ih (realKDF q)
  | pub q k ih => simp [replay,replies,Inter.eval,ih]

def firstKey (cs : List (AspisRR.Public × Wspend)) : Key :=
  (cs.map (fun c => c.2.sk)).headD 0

theorem firstKey_unique (cs : List (AspisRR.Public × Wspend)) (key : Key)
    (h : cs.length ≤ 1) (e : ∃ x w, (x,w) ∈ cs ∧ w.sk = key) : firstKey cs = key := by
  obtain ⟨x,w,hm,hk⟩ := e
  cases cs with
  | nil => simp at hm
  | cons c t =>
    cases t with
    | cons => simp at h
    | nil =>
      have he : (x,w) = c := by simpa using hm
      subst c
      exact hk

variable (D : RedData A Q T J)

def decodedKey (a : A) (t : Replies) :=
  firstKey (run realKDF (D.ext (replay (D.adv a) t)))

theorem decoded_real (a : A) (O : Q → Option AspisRR.Public) :
    decodedKey D a (replies O (D.adv a)) = firstKey (D.realCands a O) := by
  rw [decodedKey,replay_exact]
  rfl

theorem decoded_sim (a : A) (key : Key) :
    decodedKey D a (replies (D.ans a (D.table a key)) (D.adv a)) =
      (D.toSim.toQAlg.toAlg.output key a).1 := by
  rw [decoded_real]
  change _ = run realKDF ((D.toSim.prog a (R0P.ownerKey key)
    ((D.salts a).map (R0P.nullifierHash key))).map (fun l => l.headD 0))
  simp only [run_map,SimPhases.prog,RedData.toSim,F2WitnessIdeal.run_bind,Inter.run_toKQ]
  rfl

variable {Ω : Type} (L : Law Ω) (key : Ω → Key) (aux : Ω → A)
    (O : Ω → Q → Option AspisRR.Public)

def readLog (w : Ω) := replies (O w) (D.adv (aux w))
def simLog (w : Ω) := replies (D.ans (aux w) (D.table (aux w) (key w))) (D.adv (aux w))

def exceptional (E : Ω → Prop) (w : Ω) :=
  E w ∧ readLog D aux O w ≠ simLog D key aux w ∧
    decodedKey D (aux w) (readLog D aux O w) = key w ∧
    decodedKey D (aux w) (simLog D key aux w) ≠ key w

def logs (E : Ω → Prop) (a : A) : Finset Replies :=
  (((L.weights.map Prod.fst).filter (fun w => decide (aux w = a ∧
    exceptional D key aux O E w))).map (readLog D aux O)).toFinset

theorem exceptional_card (E : Ω → Prop) (a : A) :
    (fibre L key aux (exceptional D key aux O E) a).card ≤ (logs D L key aux O E a).card := by
  apply fibre_image L key aux _ a _ (decodedKey D a)
  intro w hw ha he
  refine ⟨readLog D aux O w,?_,ha ▸ he.2.2.1⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨w,List.mem_filter.mpr ⟨hw,decide_eq_true ⟨ha,he⟩⟩,rfl⟩)

#print axioms replay_exact
#print axioms firstKey_unique
#print axioms decoded_real
#print axioms decoded_sim
#print axioms exceptional_card
end AspisE2E.F2Average
