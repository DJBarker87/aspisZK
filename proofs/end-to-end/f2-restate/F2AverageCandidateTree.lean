import F2AverageCandidateBits

/-! A counted tree that uses a single owner query on the real branch.
The supplied simulator returns a constant and has a proved comparison. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.CandidateBits
open Classical F2Reduction F2WitnessIdeal IdealKeyRecovery WitnessHardnessN1 HonestCall
open AspisR1.SpendRelation (Wspend)

variable (v : Wspend)

def finish (x : AspisRR.Public) (bits : Fin 8112 → Bool) : Tree :=
  .kdf ((recover v bits).sk,none) fun _ => .done (some (x,recover v bits))

def ask : Tree := .pub none fun r =>
  match r with
  | none => .done none
  | some x => read 8112 id (finish v x)

def answer (x : AspisRR.Public) (k : Wspend) : Option (Fin 8112) → Reply
  | none => some x
  | some i => if code k i then some x else none

attribute [local irreducible] read

theorem ask_count (O : Option (Fin 8112) → Reply) (H : Key × Option Key → Key) :
    ((ask v).kdfQs O H).length ≤ 1 ∧ (replies O (ask v)).length ≤ 8113 := by
  rw [ask,Inter.kdfQs,replies,List.length_cons]
  cases O none with
  | none => exact ⟨Nat.zero_le _,show 1 ≤ 8113 by decide⟩
  | some x =>
    rw [(read_result O H 8112 id (finish v x)).2.1,(read_result O H 8112 id (finish v x)).2.2]
    simp only [finish,Inter.kdfQs,replies,List.length_cons,List.length_nil]
    exact ⟨le_rfl,le_rfl⟩

variable (x : AspisRR.Public)

theorem ask_actual (k : Wspend) (H : Key × Option Key → Key) :
    ((ask v).eval (answer x k) H).1 = some (x,k) ∧
    (ask v).kdfQs (answer x k) H = [(k.sk,none)] ∧
    (replies (answer x k) (ask v)).length = 8113 := by
  have he : vector (answer x k) 8112 id = code k := by
    funext i
    simp only [vector,id_eq,answer]
    split
    · exact (by assumption : code k i = true).symm
    · rename_i hn; exact (Bool.eq_false_iff.mpr hn).symm
  obtain ⟨h1,h2,h3⟩ := read_result (answer x k) H 8112 id (finish v x)
  rw [he] at h1 h2 h3
  simp only [finish,recover_code,Inter.eval,Inter.kdfQs,replies,List.length_nil] at h1 h2 h3
  simp only [ask,Inter.eval,Inter.kdfQs,replies,answer,List.length_cons]
  refine ⟨h1,h2,?_⟩
  exact congrArg Nat.succ h3

def data (A : Type) : RedData A (Option (Fin 8112)) Unit (Option Candidate) where
  salts := fun _ => []
  pre := fun _ _ _ => .ret ()
  ans := fun _ _ _ => none
  adv := fun _ => ask v
  ext := fun z => .ret z.1.toList

variable {A Ω : Type}

theorem data_actual (a : A) (k : Wspend) :
    (data v A).realCands a (answer x k) = [(x,k)] := by
  change ((ask v).eval (answer x k) realKDF).1.toList = _
  rw [(ask_actual v x k realKDF).1]
  rfl

theorem data_count (a : A) (pk : Key) (nfs : List Key) (O : Option (Fin 8112) → Reply)
    (j : Option Candidate × List AspisRR.Public) (H : Key × Option Key → Key) :
    (qs H ((data v A).pre a pk nfs)).length = 0 ∧
    (((data v A).adv a).kdfQs O H).length ≤ 1 ∧
    (qs H ((data v A).ext j)).length = 0 := ⟨rfl,(ask_count v O H).1,rfl⟩

theorem data_const : (data v A).toSim.toQAlg = constQ A 0 := rfl

theorem data_rom (L : Law Ω) (key : Ω → Key) (aux : Ω → A) (a : A) :
    KDFRandomOracle L key aux (data v A).toSim.toQAlg := by
  rw [data_const]
  exact kdfRandomOracle_constGuess L key aux 0 a

#print axioms ask_count
#print axioms ask_actual
#print axioms data_actual
#print axioms data_count
#print axioms data_const
#print axioms data_rom
end AspisE2E.F2Average.CandidateBits
