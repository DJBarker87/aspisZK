import AspisRRSalt7Inventory
import AspisRRSalt6ShapeN
import AspisRR196_195Blocks

/-! RR-SALT round 7, item 2: `CampaignShape2`, `CampaignShape` extended by the salt, call-record,
sampler-log, address-layout and seed fields, and its two instances `shapeN2` (for `genN`) and
`shapeR2'` (for `genR2`, the real run).

`CampaignShape2 n` extends `CampaignShape n` with model facts about one honest experiment; it is
not a hypothesis of any security theorem and has no field stating a probability or a security
conclusion.

* Address layout: `nAtt` attempts of `262144` positions per call (`nAddr = nAtt * 262144`), the
  position and attempt of an address index (`pos i = i % 262144`, `att i = i / 262144` below
  `nAddr`), and the save coordinate of an address (`coord a i`).
* Seeds: the tape is a vector of `nSeed` seeds in a finite non-empty carrier `Car`
  (`tapeEquiv`), `seedVal` reads a seed as a state (injective), `seedCoord a k` is the coordinate
  of attempt `k` of call `a`, the seed carried by an address is the value of its coordinate
  (`seedAt_eq`), and the sampler and the salts of call `j` read the tape only at the coordinates
  `seedCoord j k` (`slot_local`).
* Salt rule: `salts t h b i` is the function the published code reads its leaf salts with;
  `salts_local` (reads only the seed of its call); `salt_stop` (after the sampler segment of call
  `m`, the salt at position `i` is the oracle answer at the address of position `i` of the
  attempt `stop t H m` at which the sampler stopped, `stop < nAtt`).
* Call record: `cd_pub` (a call that publishes has the published log of `salts` and the record
  `callRec`), `cd_nopub` (a call that does not publish has an empty log and the empty run with
  reply `none`), `callRec_events` (the private run of the record has the events of the model's
  `jointRun` at those salts).
* Sampler log: `smp_mem` (the address of position `i` of the stopping attempt is in the sampler's
  log with its oracle answer).

`shapeN2 n`: one attempt per call, the tape `Fin n -> State`, `pub` always true, `stop = 0`.
`shapeR2' P acc n`: eight attempts per call, the tape `Fin (8 n) -> NZ`, `pub` is "the stopping
attempt is accepted" (`not exhaustedR`), `stop` is `stopIdx`. Every field of both is an earlier
theorem of rounds 3 to 6 or a short proof from them; nothing is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt7
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
attribute [local instance] Classical.propDecidable

/-- The seed at coordinate `c` of a seed vector, with a default outside the range. -/
def seedFun {T Car : Type} {nSeed : Nat} (e : T ≃ (Fin nSeed → Car)) (d : Car) (t : T)
    (c : Nat) : Car :=
  if h : c < nSeed then e t ⟨c, h⟩ else d

structure CampaignShape2 (n : Nat) extends CampaignShape n where
  /-- Address layout. -/
  nAtt : Nat
  nAddr_eq : nAddr = nAtt * 262144
  layout : ∀ i, i < nAddr → pos i = i % 262144 ∧ att i = i / 262144
  coord_eq : ∀ a i, i < nAddr → coord a i = ((baseN a).instanceId, Tree.C1, pos i)
  /-- Seeds. -/
  Car : Type
  carFin : Fintype Car
  carNe : Nonempty Car
  carDefault : Car
  nSeed : Nat
  tapeEquiv : Tape ≃ (Fin nSeed → Car)
  seedVal : Car → State
  seedVal_inj : Function.Injective seedVal
  seedCoord : Nat → Nat → Nat
  seedCoord_lt : ∀ a k, a < n → k < nAtt → seedCoord a k < nSeed
  seedCoord_inj : ∀ a b k l, a < n → b < n → k < nAtt → l < nAtt →
    seedCoord a k = seedCoord b l → a = b ∧ k = l
  seedAt_eq : ∀ t a i, a < n → i < nAddr →
    seedAt t a i = seedVal (seedFun tapeEquiv carDefault t (seedCoord a (att i)))
  slot_local : ∀ t t' j,
    (∀ k, k < nAtt → seedFun tapeEquiv carDefault t (seedCoord j k) =
      seedFun tapeEquiv carDefault t' (seedCoord j k)) → slot t j = slot t' j
  /-- Salt rule, call record and sampler log. -/
  salts : Tape → History → Leaf → Nat → State
  pub : Tape → History → Prop
  callRec : Tape → (Bytes → State) → History → Nat → JointCall SRun
  stop : Tape → (Bytes → State) → Nat → Nat
  stop_lt : ∀ t H m, stop t H m < nAtt
  salts_local : ∀ t t' a, slot t a = slot t' a → ∀ h i,
    salts t h (baseN a) i = salts t' h (baseN a) i
  cd_pub : ∀ t H hx, pub t hx →
    eval H (cd t 0 Round155.fixedPublic hx) =
      (Round163Core.jointLog (salts t hx) (baseN hx.replies.length) 18 H Round155.fixedPublic,
        callRec t H hx hx.replies.length)
  cd_nopub : ∀ t H hx, ¬ pub t hx →
    eval H (cd t 0 Round155.fixedPublic hx) =
      ([], Round47.replay Round155.fixedPublic hx ⟨[], [], none⟩)
  callRec_events : ∀ t H hx m,
    (callRec t H hx m).privateRun.events =
      (Round163Core.jointRun (salts t hx) (baseN m) 18 H Round155.fixedPublic).events
  salt_stop : ∀ t H m h i, i < 262144 →
    salts t (hxS (smp t) H m h) (baseN m) i = H (derive t m (stop t H m * 262144 + i))
  smp_mem : ∀ t H m i, i < 262144 →
    (derive t m (stop t H m * 262144 + i), H (derive t m (stop t H m * 262144 + i))) ∈
      (eval H (smp t m 0)).1

/-! ### `genR2` -/

theorem shapeR2_derive_at (P : PubData) (acc : AccFn) (n : Nat)
    (t : Fin (8 * n) → RoundSalt2.NZ) (m k i : Nat) (hi : i < 262144) :
    (shapeR2 P acc n).derive t m (k * 262144 + i) = addrR P m (tapeOf t m) k 0 ⟨i, hi⟩ := by
  show addrR P m (tapeOf t m) ((k * 262144 + i) / 262144) 0 (finPos (k * 262144 + i)) = _
  have h1 : (k * 262144 + i) / 262144 = k := by omega
  have h2 : finPos (k * 262144 + i) = ⟨i, hi⟩ := Fin.ext (by simp only [finPos]; omega)
  rw [h1, h2]

theorem stopIdx_le (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds) (H : Bytes → State) :
    stopIdx P acc m s H ≤ 7 := by
  have := idxFrom_le (fun k => acc m k ((attemptInputs P m s k).map H)) 7 0
  unfold stopIdx
  omega

theorem addr_mem_R2 (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m i : Nat)
    (hi : i < 262144) :
    (addrR P m (tape m) (stopIdx P acc m (tape m) H) 0 ⟨i, hi⟩,
      H (addrR P m (tape m) (stopIdx P acc m (tape m) H) 0 ⟨i, hi⟩)) ∈
      (eval H (sampleR P acc tape m 0)).1 := by
  rw [sampleR_eval]
  simp only [List.mem_append]
  left
  exact loopLog_cover P acc m (tape m) H 7 0 (stopIdx P acc m (tape m) H) (Nat.zero_le _)
    le_rfl _ (mem_attemptInputs P m (tape m) _ 0 ⟨i, hi⟩)

theorem r2_seedAt {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ) (a i : Nat) (ha : a < n)
    (hi : i < 8 * 262144) :
    RoundSalt3.tapeOf t a (i / 262144) =
      (seedFun (Equiv.refl (Fin (8 * n) → RoundSalt2.NZ)) (Classical.arbitrary RoundSalt2.NZ) t
        (8 * a + i / 262144)).1 := by
  have hk : i / 262144 < 8 := by omega
  rw [tapeOf_at t a (i / 262144) ha hk]
  have hc : 8 * a + i / 262144 < 8 * n := by omega
  simp only [seedFun, hc, dite_true]
  rfl

theorem r2_slot_local {n : Nat} (t t' : Fin (8 * n) → RoundSalt2.NZ) (j : Nat)
    (h : ∀ k, k < 8 →
      seedFun (Equiv.refl (Fin (8 * n) → RoundSalt2.NZ)) (Classical.arbitrary RoundSalt2.NZ) t
        (8 * j + k) =
      seedFun (Equiv.refl (Fin (8 * n) → RoundSalt2.NZ)) (Classical.arbitrary RoundSalt2.NZ) t'
        (8 * j + k)) :
    RoundSalt3.tapeOf t j = RoundSalt3.tapeOf t' j := by
  funext k
  by_cases hc : k < 8 ∧ 8 * j + k < 8 * n
  · have e := h k hc.1
    simp only [seedFun, hc.2, dite_true] at e
    simp only [RoundSalt3.tapeOf, hc, and_self, dite_true]
    exact congrArg Subtype.val e
  · simp only [RoundSalt3.tapeOf, hc, dite_false]

theorem r2_cd_pub (P : PubData) (acc : AccFn) {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ)
    (H : Bytes → State) (hx : History) (he : ¬ exhaustedR P acc (tapeOf t) hx) :
    eval H (callCodeR2 P acc (tapeOf t) 0 Round155.fixedPublic hx) =
      (Round163Core.jointLog (saltsR P acc (tapeOf t) hx) (baseN hx.replies.length) 18 H
        Round155.fixedPublic, callRecR P acc (tapeOf t) H hx hx.replies.length) := by
  rw [callCodeR2_pub P acc (tapeOf t) 0 _ _ he, callR_eval]

theorem shapeR2_smp (P : PubData) (acc : AccFn) (n : Nat) (t : Fin (8 * n) → RoundSalt2.NZ) :
    (shapeR2 P acc n).smp t = sampleR P acc (tapeOf t) := by
  simp only [shapeR2]

theorem r2_salt_stop (P : PubData) (acc : AccFn) {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ)
    (H : Bytes → State) (m : Nat) (h : History) (i : Nat) (hi : i < 262144) :
    saltsR P acc (tapeOf t) (hxS (sampleR P acc (tapeOf t)) H m h) (baseN m) i =
      H (addrR P m (tapeOf t m) (stopIdx P acc m (tapeOf t m) H) 0 ⟨i, hi⟩) := by
  have hh : hxS (sampleR P acc (tapeOf t)) H m h = hxR P acc (tapeOf t) H m h := by
    unfold hxS hxR stepPR
    rfl
  rw [hh]
  exact saltsR_stop P acc (tapeOf t) H m h ⟨i, hi⟩

theorem r2_salt_stop' (P : PubData) (acc : AccFn) {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ)
    (H : Bytes → State) (m : Nat) (h : History) (i : Nat) (hi : i < 262144) :
    saltsR P acc (tapeOf t) (hxS ((shapeR2 P acc n).smp t) H m h) (baseN m) i =
      H ((shapeR2 P acc n).derive t m (stopIdx P acc m (tapeOf t m) H * 262144 + i)) := by
  rw [shapeR2_smp, shapeR2_derive_at P acc n t m _ i hi]
  exact r2_salt_stop P acc t H m h i hi

theorem r2_smp_mem' (P : PubData) (acc : AccFn) {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ)
    (H : Bytes → State) (m i : Nat) (hi : i < 262144) :
    ((shapeR2 P acc n).derive t m (stopIdx P acc m (tapeOf t m) H * 262144 + i),
      H ((shapeR2 P acc n).derive t m (stopIdx P acc m (tapeOf t m) H * 262144 + i))) ∈
      (eval H ((shapeR2 P acc n).smp t m 0)).1 := by
  rw [shapeR2_smp, shapeR2_derive_at P acc n t m _ i hi]
  exact addr_mem_R2 P acc (tapeOf t) H m i hi

set_option maxRecDepth 4000 in
def shapeR2' (P : PubData) (acc : AccFn) (n : Nat) : CampaignShape2 n :=
  { shapeR2 P acc n with
    nAtt := 8
    nAddr_eq := rfl
    layout := fun _ _ => ⟨rfl, rfl⟩
    coord_eq := fun _ _ _ => rfl
    Car := RoundSalt2.NZ
    carFin := inferInstance
    carNe := inferInstance
    carDefault := Classical.arbitrary RoundSalt2.NZ
    nSeed := 8 * n
    tapeEquiv := Equiv.refl _
    seedVal := Subtype.val
    seedVal_inj := Subtype.val_injective
    seedCoord := fun a k => 8 * a + k
    seedCoord_lt := fun a k ha hk => by omega
    seedCoord_inj := fun a b k l _ _ hk hl e => by omega
    seedAt_eq := fun t a i ha hi => r2_seedAt t a i ha hi
    slot_local := fun t t' j h => r2_slot_local t t' j h
    salts := fun t h b i => saltsR P acc (tapeOf t) h b i
    pub := fun t hx => ¬ exhaustedR P acc (tapeOf t) hx
    callRec := fun t H hx m => callRecR P acc (tapeOf t) H hx m
    stop := fun t H m => stopIdx P acc m (tapeOf t m) H
    stop_lt := fun t H m => Nat.lt_succ_of_le (stopIdx_le P acc m (tapeOf t m) H)
    salts_local := fun t t' a h hx i => saltsR_congr P acc (tapeOf t) (tapeOf t') a h hx i
    cd_pub := fun t H hx he => r2_cd_pub P acc t H hx he
    cd_nopub := fun t H hx he =>
      callR2_eval_nopub P acc (tapeOf t) H 0 _ hx (not_not.mp he)
    callRec_events := fun t H hx m => rfl
    salt_stop := fun t H m h i hi => r2_salt_stop' P acc t H m h i hi
    smp_mem := fun t H m i hi => r2_smp_mem' P acc t H m i hi }

theorem shapeR2'_gen (P : PubData) (acc : AccFn) {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ)
    (C : CampN n) (D : LiteralByteProtocol.Decoder) :
    (shapeR2' P acc n).gen t C D = genR2 P acc (tapeOf t) C D :=
  shapeR2_gen P acc t C D

/-! ### `genN` -/

theorem addr_mem_N (tape : Nat → State) (H : Bytes → State) (m i : Nat) (hi : i < 262144) :
    (deriveN tape m i, H (deriveN tape m i)) ∈ (eval H (sampleN tape m 0)).1 := by
  rw [sampleN_eval]
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨deriveN tape m i, ?_, rfl⟩
  unfold inputsN
  exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩

theorem salt_stop_N (tape : Nat → State) (H : Bytes → State) (m : Nat) (h : History) (i : Nat)
    (hi : i < 262144) :
    saltsN tape (stepHx (eval H (sampleN tape m 0)) h) (baseN m) i = H (deriveN tape m i) := by
  have hmem : deriveN tape m i ∈ ((eval H (sampleN tape m 0)).1).map Prod.fst :=
    List.mem_map.mpr ⟨_, addr_mem_N tape H m i hi, rfl⟩
  have hv := foldl_put_val H (eval H (sampleN tape m 0)).1 h.table
    (fun e he => Round102.eval_entry H (sampleN tape m 0) e he) (deriveN tape m i)
  simp only [saltsN, stepHx, base_attempt]
  rw [hv, if_pos hmem]
  rfl

theorem n_seedAt {n : Nat} (t : Fin n → State) (a : Nat) :
    extTape t a = seedFun (Equiv.refl (Fin n → State)) (Classical.arbitrary State) t a := by
  unfold seedFun extTape
  split_ifs <;> first | rfl | omega

theorem shapeN_smp (n : Nat) (t : Fin n → State) :
    (shapeN n).smp t = sampleN (extTape t) := by
  simp only [shapeN]

theorem shapeN_derive (n : Nat) (t : Fin n → State) (a i : Nat) :
    (shapeN n).derive t a i = deriveN (extTape t) a i := by
  simp only [shapeN]

theorem shapeN_slot (n : Nat) (t : Fin n → State) (a : Nat) :
    (shapeN n).slot t a = extTape t a := by
  simp only [shapeN]

theorem n_salt_stop {n : Nat} (t : Fin n → State) (H : Bytes → State) (m : Nat) (h : History)
    (i : Nat) (hi : i < 262144) :
    saltsN (extTape t) (hxS (sampleN (extTape t)) H m h) (baseN m) i =
      H (deriveN (extTape t) m i) := by
  have hh : hxS (sampleN (extTape t)) H m h = stepHx (eval H (sampleN (extTape t) m 0)) h := by
    unfold hxS
    rfl
  rw [hh]
  exact salt_stop_N (extTape t) H m h i hi

theorem n_salt_stop' {n : Nat} (t : Fin n → State) (H : Bytes → State) (m : Nat) (h : History)
    (i : Nat) (hi : i < 262144) :
    saltsN (extTape t) (hxS ((shapeN n).smp t) H m h) (baseN m) i =
      H ((shapeN n).derive t m (0 * 262144 + i)) := by
  rw [shapeN_smp, shapeN_derive, Nat.zero_mul, Nat.zero_add]
  exact n_salt_stop t H m h i hi

theorem n_smp_mem' {n : Nat} (t : Fin n → State) (H : Bytes → State) (m i : Nat)
    (hi : i < 262144) :
    ((shapeN n).derive t m (0 * 262144 + i), H ((shapeN n).derive t m (0 * 262144 + i))) ∈
      (eval H ((shapeN n).smp t m 0)).1 := by
  rw [shapeN_smp, shapeN_derive, Nat.zero_mul, Nat.zero_add]
  exact addr_mem_N (extTape t) H m i hi

theorem n_slot_local {n : Nat} (t t' : Fin n → State) (j : Nat)
    (h : seedFun (Equiv.refl (Fin n → State)) (Classical.arbitrary State) t j =
      seedFun (Equiv.refl (Fin n → State)) (Classical.arbitrary State) t' j) :
    (shapeN n).slot t j = (shapeN n).slot t' j := by
  rw [shapeN_slot, shapeN_slot, n_seedAt, n_seedAt]
  exact h

set_option maxRecDepth 4000 in
def shapeN2 (n : Nat) : CampaignShape2 n :=
  { shapeN n with
    nAtt := 1
    nAddr_eq := by show 262144 = 1 * 262144; norm_num
    layout := fun i hi => ⟨(Nat.mod_eq_of_lt hi).symm, (Nat.div_eq_of_lt hi).symm⟩
    coord_eq := fun _ _ _ => rfl
    Car := State
    carFin := inferInstance
    carNe := inferInstance
    carDefault := Classical.arbitrary State
    nSeed := n
    tapeEquiv := Equiv.refl _
    seedVal := id
    seedVal_inj := fun _ _ h => h
    seedCoord := fun a _ => a
    seedCoord_lt := fun a k ha hk => ha
    seedCoord_inj := fun a b k l _ _ hk hl e => ⟨e, by omega⟩
    seedAt_eq := fun t a i ha hi => n_seedAt t a
    slot_local := fun t t' j h => n_slot_local t t' j (h 0 Nat.one_pos)
    salts := fun t h b i => saltsN (extTape t) h b i
    pub := fun _ _ => True
    callRec := fun t H hx m => callRecN (extTape t) H hx m
    stop := fun _ _ _ => 0
    stop_lt := fun _ _ _ => Nat.one_pos
    salts_local := fun t t' a h hx i => salts_congr (extTape t) (extTape t') a h hx i
    cd_pub := fun t H hx _ => callN_eval (extTape t) H 0 hx
    cd_nopub := fun t H hx he => absurd trivial he
    callRec_events := fun t H hx m => rfl
    salt_stop := fun t H m h i hi => n_salt_stop' t H m h i hi
    smp_mem := fun t H m i hi => n_smp_mem' t H m i hi }

theorem shapeN2_gen {n : Nat} (t : Fin n → State) (C : CampN n) (D : LiteralByteProtocol.Decoder) :
    (shapeN2 n).gen t C D = genN (extTape t) C D :=
  shapeN_gen t C D

#print axioms shapeR2_derive_at
#print axioms addr_mem_R2
#print axioms shapeR2'
#print axioms shapeR2'_gen
#print axioms addr_mem_N
#print axioms salt_stop_N
#print axioms shapeN2
#print axioms shapeN2_gen
end AspisRR.RoundSalt7
end
