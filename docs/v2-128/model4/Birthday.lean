import priv3.Secure

noncomputable section
namespace V2Model.Work
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.SimSound3
open V2.ZK3 V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def birthday (s : ℕ) : ℝ := (s.choose 2 : ℝ) / radix
def marked (s : ℕ) : ℝ := (s : ℝ) * (s + 1 : ℝ) / radix

/-- The two summands count earlier answers and marked digest fields respectively. -/
theorem splitJ (s : ℕ) : (J s : ℝ) = birthday s + marked s := by
  unfold J birthday marked radix
  push_cast
  rw [add_div]
  norm_num

private def remaining (prior calls : ℕ) : ℝ :=
  ((calls.choose 2 : ℝ) + (calls : ℝ) * prior) / radix

private theorem step (p q : ℕ) :
    (p : ℝ) / radix + remaining (p+1) q = remaining p (q+1) := by
  unfold remaining
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  push_cast
  ring

/-- Condition on an arbitrary collision-free prefix. Only a fresh key can
introduce a collision. Repeating a request still consumes a query slot. -/
private theorem extend (u : User) (q : ℕ) (tr : Exchange.Trace)
    (clean : ¬ HasPureCollision tr) :
    yes ((uniformOfFintype (Words q)).map fun w =>
      decide (HasPureCollision (byteRun u q tr w))) ≤ remaining tr.length q := by
  induction q generalizing tr with
  | zero =>
    have eq : (fun w : Words 0 => decide (HasPureCollision (byteRun u 0 tr w))) =
        fun _ => false := funext fun _ => decide_eq_false clean
    rw [eq, show (uniformOfFintype (Words 0)).map (fun _ => false) = PMF.pure false from
      PMF.map_const _ false]
    simp [yes, remaining]
  | succ q ih =>
    let b := u q tr
    let next := fun d : Digest => (b, (tr.lookup b).getD d) :: tr
    have law :
        ((uniformOfFintype (Words (q+1))).map fun w =>
          decide (HasPureCollision (byteRun u (q+1) tr w))) =
        (uniformOfFintype Digest).bind fun d => (uniformOfFintype (Words q)).map fun w =>
          decide (HasPureCollision (byteRun u q (next d) w)) := by
      exact uniform_words_succ (fun d w =>
        PMF.pure (decide (HasPureCollision (byteRun u q (next d) w))))
    rw [law, ← step]
    have safe (d : Digest) (fresh : d ∉ tr.map Prod.snd) : ¬ HasPureCollision (next d) := by
      unfold next
      rw [hasPureCollision_cons_iff]
      rintro (old | ⟨kv, mem, ne, eq⟩)
      · exact clean old
      cases hit : tr.lookup b with
      | none =>
        rw [hit, Option.getD_none] at eq
        exact fresh (List.mem_map.mpr ⟨kv,mem,eq⟩)
      | some y =>
        rw [hit, Option.getD_some] at eq
        exact clean ⟨kv,mem,(b,y),mem_of_lookup_eq_some hit,ne,eq⟩
    refine (yes_bind_uniform_le_chance_add (fun d : Digest => d ∈ tr.map Prod.snd) _ (remaining (tr.length+1) q)
      (by unfold remaining; positivity) (fun d hd => ih (next d) (safe d hd))).trans ?_
    refine add_le_add ?_ le_rfl
    rw [chance_uniform_eq, Fintype.card_fin]
    have card : (Finset.univ.filter (fun d : Digest => d ∈ tr.map Prod.snd)).card ≤
        (tr.map Prod.snd).length :=
      (Finset.card_le_card fun d hd => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hd ⊢
        exact hd).trans
        (List.toFinset_card_le _)
    rw [List.length_map] at card
    exact div_le_div_of_nonneg_right (by exact_mod_cast card) (Nat.cast_nonneg _)

theorem adaptiveBirthday (u : User) (s : ℕ) :
    yes ((uniformOfFintype (Words s)).map fun w =>
      decide (HasPureCollision (byteRun u s [] w))) ≤ birthday s := by
  have clean : ¬ HasPureCollision [] := by rintro ⟨_,h,_⟩; cases h
  simpa [remaining,birthday] using extend u s [] clean

/-- The same estimate on the entire pure tape of the PIN-3 simulator. -/
theorem campaignBirthday {I V : Type} {n r : ℕ} (family : I → PublicPayment)
    (client : Client I V n r) :
    V2.Campaign.mass (simWorldLaw V2.Cost2.v2EquivF_comp n r)
      (fun sw => HasPureCollision (Live.sim family client sw).tr_pure_final) ≤
      birthday (r + 1124*n) := by
  unfold V2.Campaign.mass simWorldLaw
  rw [PMF.map_bind, show V2.ZK.yes = V2.ZK3.yes by rfl]
  refine yes_bind_le _ _ _ (by unfold birthday; positivity) fun ω _ => ?_
  rw [PMF.map_comp]
  simp only [Function.comp_def, Live.sim, execSim_tr_pure_eq_byteRun]
  exact adaptiveBirthday _ _

#print axioms splitJ
#print axioms adaptiveBirthday
#print axioms campaignBirthday
end V2Model.Work
