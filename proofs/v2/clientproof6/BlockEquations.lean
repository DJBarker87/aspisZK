import TraceSchedule
import ClientPublic
noncomputable section
namespace V2.ClientProof.Round
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Matrix
open V2.ClientProof (Words)
open V2.ClientProof.Construction
open ZK3.Campaign.Seeded.Online Coupling.R3
open AspisV2Client aspis_statement.pool_v1.f5w24_trace aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option pp.maxSteps 140
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

theorem emptyRoots_eq :
    ∀ l : Fin 20, ∀ k : Fin 10,
      ((Path.empty l.val).val[k.val]?.getD 0#u32).val =
        (Payment.emptyRoots[l.val]?.getD [])[k.val]?.getD 0 := by
  with_unfolding_all decide

theorem emptyWordAt (l : Nat) (hl : l < 20) (k : Fin 10) :
    wordAt (Path.empty l).val k.val = (((Payment.emptyRoots[l]?.getD [])[k.val]?.getD 0 : Nat) : M24) := by
  unfold wordAt
  rw [emptyRoots_eq ⟨l,hl⟩ k]

theorem carry_spec (s : Payment.Statement) (hc : Payment.carry s < 20) :
    s.appendIndex.testBit (Payment.carry s) = false ∧
    ∀ j < Payment.carry s, s.appendIndex.testBit j = true := by
  unfold Payment.carry at hc ⊢
  cases hf : (List.range 20).find? (fun j => !(s.appendIndex.testBit j)) with
  | none => simp [hf] at hc
  | some k =>
    simp only [hf,Option.getD_some] at hc ⊢
    have h1 := List.find?_some hf
    simp only [Bool.not_eq_true'] at h1
    refine ⟨h1,fun j hj => ?_⟩
    have h2 := List.find?_eq_some_iff_append.mp hf
    obtain ⟨_,xs,ys,eq,noneBefore⟩ := h2
    have hlen : j < (List.range 20).length := by rw [List.length_range]; omega
    have hmem : j ∈ xs := by
      have hxs : xs.length = k := by
        have hget := congrArg (fun l : List Nat => l[xs.length]?) eq
        rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero] at hget
        have hxl : xs.length < 20 := by
          have := congrArg List.length eq; simp at this; omega
        rw [List.getElem?_eq_getElem (by rw [List.length_range]; exact hxl),List.getElem_range] at hget
        exact Option.some.inj hget
      have hjx : j < xs.length := by omega
      have hget := congrArg (fun l : List Nat => l[j]?) eq
      rw [List.getElem?_eq_getElem hlen,List.getElem_range,List.getElem?_append_left hjx,
        List.getElem?_eq_getElem hjx] at hget
      rw [Option.some.inj hget]
      exact List.getElem_mem hjx
    have hnb := noneBefore j hmem
    cases htb : s.appendIndex.testBit j
    · simp [htb] at hnb
    · rfl

theorem digest24_row (d : Payment.Digest) (k : Fin 10) :
    digest24OfArray (Builder.row d) k = d k := by
  simp only [digest24OfArray,Builder.row,Builder.valArr,List.getElem_ofFn,UScalar.ofNatCore_val_eq]
  exact ZMod.natCast_zmod_val (d k)

theorem wordAt_row (d : Payment.Digest) (k : Fin 10) :
    wordAt (Builder.row d).val k.val = d k := by
  have lt : k.val < (Builder.row d).val.length := by rw [Array.property]; exact k.isLt
  simp only [wordAt,List.getElem?_eq_getElem lt,Option.getD_some]
  exact digest24_row d k

theorem wordAt_front (f : Nat → Payment.Digest) (l : Nat) (hl : l < 20) (k : Fin 10) :
    wordAt (Path.get (Builder.front f).val l).val k.val = f l k := by
  have lt : l < (Builder.front f).val.length := by rw [Array.property]; exact hl
  have eq : Path.get (Builder.front f).val l = Builder.row (f l) := by
    rw [Path.get,List.getElem?_eq_getElem lt,Option.getD_some]
    simp only [Builder.front,Builder.valArr,List.getElem_ofFn]
  rw [eq]
  exact wordAt_row (f l) k

theorem wordAt_words (w : Words) (k : Fin 10) :
    wordAt w.val k.val = digest24OfArray w k := by
  have lt : k.val < w.val.length := by rw [w.property]; exact k.isLt
  simp only [wordAt,digest24OfArray,List.getElem?_eq_getElem lt,Option.getD_some]

theorem embed_nat (n : Nat) : embed (n : M24) = (n : F) := map_natCast embed n

theorem pairInit_val (r : Words) (b : Bool) (i : Fin 24) :
    pairInit r b i =
      if i.val < 10 then 0
      else if i.val < 20 then wordAt r.val (i.val - 10)
      else if i.val = 22 then (if b then 1 else 0)
      else if i.val = 23 then (0x41531006 : M24)
      else 0 := by
  unfold pairInit wordAt
  have hz : zeros.length = 10 := rfl
  have hr : r.val.length = 10 := r.property
  by_cases h10 : i.val < 10
  · rw [ite_eq_left h10,List.append_assoc,List.getElem?_append_left (by omega)]
    simp only [zeros,List.getElem?_replicate,h10,ite_true,Option.getD_some,UScalar.ofNatCore_val_eq,Nat.cast_zero]
  · rw [ite_eq_right h10]
    by_cases h20 : i.val < 20
    · rw [ite_eq_left h20,List.append_assoc,List.getElem?_append_right (by omega),hz,
        List.getElem?_append_left (by omega)]
    · rw [ite_eq_right h20,List.append_assoc,List.getElem?_append_right (by omega),hz,
        List.getElem?_append_right (by omega),hr]
      have hge : 20 ≤ i.val := by omega
      have hlt : i.val < 24 := i.isLt
      interval_cases e : i.val
      · simp
      · simp
      · cases b <;> simp
      · simp

theorem nodeInit_val (r : Words) (i : Fin 24) :
    nodeInit r i =
      if i.val < 10 then 0
      else if i.val < 20 then wordAt r.val (i.val - 10)
      else if i.val = 23 then (0x41531005 : M24)
      else 0 := by
  unfold nodeInit wordAt
  have hz : zeros.length = 10 := rfl
  have hr : r.val.length = 10 := r.property
  by_cases h10 : i.val < 10
  · rw [ite_eq_left h10,List.append_assoc,List.getElem?_append_left (by omega)]
    simp only [zeros,List.getElem?_replicate,h10,ite_true,Option.getD_some,UScalar.ofNatCore_val_eq,Nat.cast_zero]
  · rw [ite_eq_right h10]
    by_cases h20 : i.val < 20
    · rw [ite_eq_left h20,List.append_assoc,List.getElem?_append_right (by omega),hz,
        List.getElem?_append_left (by omega)]
    · rw [ite_eq_right h20,List.append_assoc,List.getElem?_append_right (by omega),hz,
        List.getElem?_append_right (by omega),hr]
      have hge : 20 ≤ i.val := by omega
      have hlt : i.val < 24 := i.isLt
      interval_cases e : i.val <;> simp

theorem wordAt_append_left {xs ys : List U32} {j : Nat} (h : j < xs.length) :
    wordAt (xs ++ ys) j = wordAt xs j := by
  simp only [wordAt,List.getElem?_append_left h]

theorem wordAt_append_right {xs ys : List U32} {j : Nat} (h : xs.length ≤ j) :
    wordAt (xs ++ ys) j = wordAt ys (j - xs.length) := by
  simp only [wordAt,List.getElem?_append_right h]

theorem rateZeroTail (D : Geometry M F G) {t : CTrace} {b : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (sl : Slot t b s r z) (zt : ZeroTails t)
    (ch : Nat) (hr : ∀ k, ch ≤ k → k < 14 → r k = 0)
    (k : Nat) (hlo : ch ≤ k) (hhi : k < 24) :
    cell (Construction.matrix D t) (16*b + 12) k = 0 := by
  by_cases h14 : k < 14
  · rw [cellRate D hb sl k h14,hr k hlo h14,map_zero]
  · exact cellTail D hb zt k (by omega) hhi

theorem rateDomainEq (D : Geometry M F G) {t : CTrace} {b : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (sl : Slot t b s r z) (zt : ZeroTails t)
    (dom : M24) (hr : ∀ k < 14, r k = if k = 0 then dom else 0)
    (k : Nat) (hhi : k < 24) :
    cell (Construction.matrix D t) (16*b + 12) k = if k = 0 then embed dom else 0 := by
  by_cases h14 : k < 14
  · rw [cellRate D hb sl k h14,hr k h14]
    split <;> simp
  · rw [ite_eq_right (by omega)]
    exact cellTail D hb zt k (by omega) hhi

theorem blockDigestEq (D : Geometry M F G) {t : CTrace} {b : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (sl : Slot t b s r z) (d : Payment.Digest)
    (hd : digestOfState24 z = d) (k : Fin 10) :
    cell (Construction.matrix D t) (16*b + 11) k.val - algebraMap M F (d k) = 0 := by
  rw [cellOut D hb sl ⟨k.val,by omega⟩]
  have e : z ⟨k.val,by omega⟩ = d k := congrFun hd k
  rw [e]
  exact sub_self _

private theorem zeroWords_val (k : Nat) :
    wordAt (Array.repeat 10#usize aspis_core.field.M31.ZERO).val k = 0 := by
  unfold wordAt
  simp only [Array.repeat,Array.from_val,List.getElem?_replicate,aspis_core.field.M31.ZERO]
  split <;> simp

theorem checkAllBlocks (st : Payment.Statement) (D : Geometry M F G) (t : CTrace)
    (hasSlot : ∀ b < 57, ∃ s r z, Slot t b s r z)
    (hInit : ∀ b < 57, ∀ i < 24, initialD1 st b (cell (Construction.matrix D t) (16*b)) i = 0)
    (hRate : ∀ b < 57, ∀ k, chunk st b ≤ k → k < 24 →
      cell (Construction.matrix D t) (16*b + 12) k - algebraMap M F (domainWord st b k) = 0)
    (hDig : ∀ b < 57, ∀ o < 16, (o = 0 ∨ o = 11 ∨ o = 12) → ∀ k : Fin 10,
      digests st (16*b + o) (cell (Construction.matrix D t) (16*b + o)) k = 0)
    (hScal : ∀ b < 57, ∀ o < 16, (o = 0 ∨ o = 11 ∨ o = 12) → ∀ i, 94 ≤ i → i < 96 →
      scalar st (16*b + o) (cell (Construction.matrix D t) (16*b + o)) i = 0) :
    Construction.Auxiliary.Blocks st D t := by
  intro row j hlt pend
  let r := (number row).val
  let b := r / 16
  let o := r % 16
  have hb : b < 57 := by omega
  have hr : r = 16 * b + o := by omega
  have hdiv : (16 * b + o) / 16 = b := by omega
  have hmod : (16 * b + o) % 16 = o := by omega
  unfold Pin3.lanes
  dsimp only
  by_cases hj : j.val < 7
  · rw [ite_eq_left hj]
    change pending st r j.val at pend
    unfold pending at pend
    rw [ite_eq_left hj] at pend
    obtain ⟨s,rt,z,sl⟩ := hasSlot b hb
    have ho : o < 11 := pend.2
    change poseidon r (cell (Construction.matrix D t) r) (cell (Construction.matrix D t) (r+1))
      (cell (Construction.matrix D t) (r ^^^ 12)) j.val = 0
    rw [hr]
    exact slotPoseidon D t b s rt z hb sl o ho j.val
  · rw [ite_eq_right hj]
    change pending st r j.val at pend
    unfold pending at pend
    rw [ite_eq_right hj,ite_eq_left hb] at pend
    have hor : o = 0 ∨ o = 11 ∨ o = 12 := by
      rcases pend with h0|h12|⟨h11,_,_⟩
      · exact .inl h0
      · exact .inr (.inr h12)
      · exact .inr (.inl h11)
    unfold pack
    apply Finset.sum_eq_zero
    intro k _
    apply mul_eq_zero_of_right
    let idx := 4*(j.val - 7) + k.val
    have hidx : idx < 96 := by omega
    change paymentD1 st r (cell (Construction.matrix D t) r)
      (cell (Construction.matrix D t) (r + 1)) (cell (Construction.matrix D t) (r ^^^ 12)) idx = 0
    rw [hr]
    unfold paymentD1
    by_cases h24 : idx < 24
    · rw [ite_eq_left h24,ite_eq_right (by omega : 16*b + o ≠ 1017),hmod,hdiv]
      by_cases ho0 : o = 0
      · rw [ho0,ite_eq_left rfl,Nat.add_zero]; exact hInit b hb idx h24
      · rw [ite_eq_right ho0]
    · rw [ite_eq_right h24]
      by_cases h48 : idx < 48
      · rw [ite_eq_left h48,hdiv,hmod]
        by_cases ho12 : o = 12
        · rw [ho12]
          by_cases hch : chunk st b ≤ idx - 24
          · rw [ite_eq_left ⟨hb,rfl,hch⟩]; exact hRate b hb (idx - 24) hch (by omega)
          · rw [ite_eq_right (fun h => hch h.2.2),ite_eq_right (by omega)]
        · rw [ite_eq_right (fun h => ho12 h.2.1),ite_eq_right (by omega)]
      · rw [ite_eq_right h48]
        by_cases h84 : idx < 84
        · rw [ite_eq_left h84,ite_eq_right (by omega),ite_eq_right (by omega)]
        · rw [ite_eq_right h84]
          by_cases h94 : idx < 94
          · simp only [h94, ↓reduceDIte]; exact hDig b hb o (by omega) hor ⟨idx - 84,by omega⟩
          · simp only [h94, ↓reduceDIte]; exact hScal b hb o (by omega) hor idx (by omega) hidx

private theorem digestAppendBlocks (st : Payment.Statement) (D : Geometry M F G) (t' : CTrace)
    {s : Snapshot} {pair lW rW : Words} {occB : Bool} {after' : PairVerifiedAfterstate24}
    (app : AppendRecord s pair lW rW occB after' t')
    (eqSnap : s.next_pair_index.val = st.appendIndex)
    (eqFront : ∀ l < 20, ∀ k : Fin 10, wordAt (Path.get s.frontier.val l).val k.val = st.frontier l k)
    (eqRoot : digest24OfArray after'.next_root = st.nextRoot)
    (eqAfter : ∀ hc : Payment.carry st < 20,
      after'.next_frontier.val[Payment.carry st]? = some (appendVal s (Payment.carry st) 0#usize pair) →
      digest24OfArray (appendVal s (Payment.carry st) 0#usize pair) = st.after (Payment.carry st))
    (b : Nat) (hb : b < 57) (o : Nat) (ho : o < 16) (hor : o = 0 ∨ o = 11 ∨ o = 12) (k : Fin 10)
    (h56 : b = 56 → cell (Construction.matrix D t') (16*56 + 11) k.val - algebraMap M F (st.anchor k) = 0)
    (h26 : b = 26 → cell (Construction.matrix D t') (16*26 + 11) k.val - algebraMap M F (st.nullifier k) = 0)
    (h28 : b = 28 → st.transfer = true → cell (Construction.matrix D t') (16*28 + 11) k.val - algebraMap M F (st.recipient k) = 0)
    (h31 : b = 31 → cell (Construction.matrix D t') (16*31 + 11) k.val - algebraMap M F (st.change k) = 0) :
    digests st (16*b + o) (cell (Construction.matrix D t') (16*b + o)) k = 0 := by
  unfold digests
  have hdiv : (16*b + o) / 16 = b := by omega
  have hmod : (16*b + o) % 16 = o := by omega
  dsimp only
  rw [hdiv,hmod]
  rcases hor with rfl|rfl|rfl
  · rw [ite_eq_right (by decide : (0 : Nat) ≠ 11)]
    by_cases happ : 34 ≤ b ∧ b < 54
    · rw [ite_eq_left happ]
      by_cases htb : st.appendIndex.testBit (b - 34) = true
      · rw [ite_eq_left htb,ite_eq_right (by decide : (0 : Nat) ≠ 12)]
      · rw [ite_eq_right htb,ite_eq_left rfl]
        have htb' : s.next_pair_index.val.testBit (b - 34) = false := by
          rw [eqSnap]; cases h0 : st.appendIndex.testBit (b - 34); rfl; exact absurd h0 htb
        have st' := app.levels (b - 34) (by omega)
        rw [htb',show 34 + (b - 34) = b by omega] at st'
        simp only [Bool.false_eq_true,ite_false] at st'
        rw [Nat.add_zero,cellInit D hb st'.1 ⟨10 + k.val,by omega⟩,nodeInit_val]
        simp only [show ¬(10 + k.val < 10) by omega,ite_false,show 10 + k.val < 20 by omega,
          ite_true,show 10 + k.val - 10 = k.val by omega,emptyWordAt (b - 34) (by omega) k,embed_nat,sub_self]
    · rw [ite_eq_right happ]
  · rw [ite_eq_left rfl]
    have t56 : (if b = 56 then cell (Construction.matrix D t') (16*b + 11) k.val - algebraMap M F (st.anchor k) else 0) = 0 := by
      by_cases e : b = 56; · subst e; rw [ite_eq_left rfl]; exact h56 rfl
      · rw [ite_eq_right e]
    have t26 : (if b = 26 then cell (Construction.matrix D t') (16*b + 11) k.val - algebraMap M F (st.nullifier k) else 0) = 0 := by
      by_cases e : b = 26; · subst e; rw [ite_eq_left rfl]; exact h26 rfl
      · rw [ite_eq_right e]
    have t28 : (if b = 28 ∧ st.transfer = true then cell (Construction.matrix D t') (16*b + 11) k.val - algebraMap M F (st.recipient k) else 0) = 0 := by
      by_cases e : b = 28 ∧ st.transfer = true
      · rw [ite_eq_left e]; obtain ⟨rfl,ht⟩ := e; exact h28 rfl ht
      · rw [ite_eq_right e]
    have t31 : (if b = 31 then cell (Construction.matrix D t') (16*b + 11) k.val - algebraMap M F (st.change k) else 0) = 0 := by
      by_cases e : b = 31; · subst e; rw [ite_eq_left rfl]; exact h31 rfl
      · rw [ite_eq_right e]
    have t53 : (if b = 53 then cell (Construction.matrix D t') (16*b + 11) k.val - algebraMap M F (st.nextRoot k) else 0) = 0 := by
      split; next e =>
        subst e
        have st' := app.levels 19 (by decide)
        have hnr : digest24OfArray (appendVal s 20 0#usize pair) = st.nextRoot := by rw [← app.rootEq]; exact eqRoot
        split at st' <;> exact blockDigestEq D (by decide) st'.1 st.nextRoot (st'.2.trans hnr) k
      rfl
    have tCarry : (if Payment.carry st < 20 ∧ b = 33 + Payment.carry st then
        cell (Construction.matrix D t') (16*b + 11) k.val - algebraMap M F (st.after (Payment.carry st) k) else 0) = 0 := by
      split; next e =>
        obtain ⟨hc,rfl⟩ := e
        obtain ⟨hcf,hcprev⟩ := carry_spec st hc
        have hget := app.carryEq (Payment.carry st) hc (by rw [eqSnap]; exact hcf)
          (fun j hj => by rw [eqSnap]; exact hcprev j hj)
        have hft := eqAfter hc hget
        by_cases cz : Payment.carry st = 0
        · rw [cz] at hft ⊢
          exact blockDigestEq D (by decide) app.b33 (st.after 0) (app.b33Out.trans hft) k
        · have st' := app.levels (Payment.carry st - 1) (by omega)
          rw [show 34 + (Payment.carry st - 1) = 33 + Payment.carry st by omega,
            show Payment.carry st - 1 + 1 = Payment.carry st by omega] at st'
          split at st' <;> exact blockDigestEq D (by omega) st'.1 (st.after (Payment.carry st)) (st'.2.trans hft) k
      rfl
    rw [t56,t26,t28,t31,t53,tCarry]; simp
  · rw [ite_eq_right (by decide : (12 : Nat) ≠ 11)]
    by_cases happ : 34 ≤ b ∧ b < 54
    · rw [ite_eq_left happ]
      by_cases htb : st.appendIndex.testBit (b - 34) = true
      · rw [ite_eq_left htb,ite_eq_left rfl]
        have htb' : s.next_pair_index.val.testBit (b - 34) = true := by rw [eqSnap]; exact htb
        have st' := app.levels (b - 34) (by omega)
        rw [htb',show 34 + (b - 34) = b by omega] at st'
        simp only [ite_true] at st'
        rw [cellRate D hb st'.1 k.val (by omega)]
        unfold leftRate
        rw [ite_eq_left k.isLt,eqFront (b - 34) (by omega) k]
        exact sub_self _
      · rw [ite_eq_right htb,ite_eq_right (by decide : (12 : Nat) ≠ 0)]
    · rw [ite_eq_right happ]

private theorem nodeInitialEq (D : Geometry M F G) {t' : CTrace} {b : Nat} {rW : Words} {r' : Nat → M24} {z' : State24}
    (hb : b < 57) (sl : Slot t' b (nodeInit rW) r' z') (c : Fin 24) (h10 : ¬(10 ≤ c.val ∧ c.val < 20)) :
    cell (Construction.matrix D t') (16*b) c.val - (if c.val = 23 then (0x41531005 : F) else 0) = 0 := by
  rw [cellInit D hb sl c,nodeInit_val]
  split_ifs <;> first | omega | simp [embed_nat,map_ofNat]

private theorem spongeInitialEq (D : Geometry M F G) {t' : CTrace} {b dom len : Nat} {r' : Nat → M24} {z' : State24}
    (hb : b < 57) (sl : Slot t' b (ClientProof.initial dom len) r' z') (c : Fin 24) :
    cell (Construction.matrix D t') (16*b) c.val -
      (if c.val = 14 then (dom : F) else if c.val = 15 then (len : F) else 0) = 0 := by
  rw [cellInit D hb sl c]; unfold ClientProof.initial
  split_ifs <;> first | omega | simp [embed_nat,map_ofNat]

private theorem zeroInitialEq (D : Geometry M F G) {t' : CTrace} {b : Nat} {r' : Nat → M24} {z' : State24}
    (hb : b < 57) (sl : Slot t' b (fun _ => 0) r' z') (c : Fin 24) :
    cell (Construction.matrix D t') (16*b) c.val - (if c.val = 14 then (0 : F) else if c.val = 15 then 0 else 0) = 0 := by
  rw [cellInit D hb sl c,map_zero]; split_ifs <;> simp

private theorem leftRateTailEq (D : Geometry M F G) {t' : CTrace} {b : Nat} {lW : Words} {s' z' : State24}
    (hb : b < 57) (sl : Slot t' b s' (leftRate lW) z') (zt : ZeroTails t')
    (k : Nat) (hk10 : 10 ≤ k) (h24 : k < 24) :
    cell (Construction.matrix D t') (16*b + 12) k = 0 :=
  rateZeroTail D hb sl zt 10 (fun j hj _ => by unfold leftRate; rw [ite_eq_right (by omega)]) k hk10 h24

private theorem noteAssetEq (D : Geometry M F G) {t' : CTrace} {b : Nat} {s' z' : State24}
    {oW sW : Words} {v a : U32} (hb : b < 57)
    (sl : Slot t' b s' (fun j => if j < 8 then wordAt (oW.val ++ sW.val ++ [v, a]) (14 + j) else 0) z')
    (asset : M24) (eqA : (a.val : M24) = asset) :
    cell (Construction.matrix D t') (16*b + 12) 7 - algebraMap M F asset = 0 := by
  rw [cellRate D hb sl 7 (by decide)]
  simp only [show 7 < 8 by decide,ite_true,show 14 + 7 = 21 by decide]
  have h21 : wordAt (oW.val ++ sW.val ++ [v, a]) 21 = (a.val : M24) := by
    rw [wordAt_append_right (by rw [List.length_append,oW.property,sW.property]; decide)]
    have : 21 - (oW.val ++ sW.val).length = 1 := by rw [List.length_append,oW.property,sW.property]; rfl
    rw [this]; rfl
  rw [h21,eqA]; exact sub_self _

theorem transferBlockEquations (pubIn : PrivateTransferPublic24) (x : Construction.Input)
    (rec ch : Construction.Output) (snap : Snapshot) (lane : U8) (ckpt : U64)
    (h : Send pubIn x rec ch snap) (p : Wire.PublicPayment)
    (fields : Request.fields (.send pubIn x rec ch snap lane ckpt) = Request.inputs p)
    (treeOK : Request.correctTree p) (D : Geometry M F G) :
    Construction.Auxiliary.Blocks p.data.toStatement D (made (.send pubIn x rec ch snap lane ckpt) h) := by
  let st := p.data.toStatement
  have hPub : published (.send pubIn x rec ch snap lane ckpt) h = unstatement (Builder.pub p) := by
    rw [← statement_roundtrip (published (.send pubIn x rec ch snap lane ckpt) h),
      Request.builtStatement (.send pubIn x rec ch snap lane ckpt) h p fields treeOK]
  have hRun := (built (.send pubIn x rec ch snap lane ckpt) h).1
  obtain ⟨t',after',owner,dCh,dRec,pair,chSaltSt,recSaltSt,hTr,recT⟩ :=
    transferSlots pubIn x rec ch snap lane ckpt h
  have eqPair := core.result.Result.Ok.inj (Result.ok_injective (hRun.symm.trans hTr))
  have eqT : made (.send pubIn x rec ch snap lane ckpt) h = t' := congrArg Prod.fst eqPair
  have eqPub : published (.send pubIn x rec ch snap lane ckpt) h =
      ⟨.PrivateTransfer pubIn,⟨snap,after',lane,ckpt⟩⟩ := congrArg Prod.snd eqPair
  have hEqPub' : ⟨.PrivateTransfer pubIn,⟨snap,after',lane,ckpt⟩⟩ = unstatement (Builder.pub p) :=
    eqPub.symm.trans hPub
  have hTrans : p.data.transfer = true := by
    have hpay := congrArg (fun q : CPublic => q.payment) hEqPub'
    cases ht : p.data.transfer
    · simp [unstatement,Builder.pub,Builder.variant,ht] at hpay
    · rfl
  have eqPubIn : pubIn = ⟨Builder.addr32 p.data.pool,Builder.addr32 p.data.domain,Builder.sequence p,
      Builder.row p.data.anchor,Builder.row p.data.nullifier,Builder.word p.data.asset,
      Builder.row p.data.recipient,Builder.row p.data.change,Builder.word p.data.fee,
      Builder.addr32 p.data.payout,Builder.addr32 p.envelope.delivery,Builder.expiry p⟩ := by
    have hpay := congrArg (fun q : CPublic => q.payment) hEqPub'
    simp only [unstatement,Builder.pub,Builder.variant,hTrans,ite_true,Builder.transfer] at hpay
    exact PaymentPublic24.PrivateTransfer.inj hpay
  have eqSnap : snap = ⟨Builder.addr32 p.data.livePool,Builder.addr32 p.data.liveDomain,
      Builder.counter p,Builder.index p,Builder.row p.data.current,Builder.front p.data.frontier⟩ := by
    have hs := congrArg (fun q : CPublic => q.transition.live_snapshot) hEqPub'
    simp only [unstatement,Builder.pub] at hs; exact hs
  have eqAfter : after' = ⟨Builder.after p,Builder.row p.data.nextRoot,Builder.front p.data.after⟩ := by
    have ha := congrArg (fun q : CPublic => q.transition.candidate_afterstate) hEqPub'
    simp only [unstatement,Builder.pub] at ha; exact ha
  have eqIdx : snap.next_pair_index.val = st.appendIndex := by rw [eqSnap]; rfl
  have eqAsset : (pubIn.asset_id.val : M24) = p.data.asset := by rw [eqPubIn]; exact ZMod.natCast_zmod_val p.data.asset
  rw [eqT]
  have com := recT.common
  have app := recT.app
  apply checkAllBlocks st D t'
  · intro b hb
    by_cases h0 : b = 0; · subst b; exact ⟨_,_,_,com.b0⟩
    by_cases h1 : b = 1; · subst b; exact ⟨_,_,_,com.b1⟩
    by_cases h2 : b = 2; · subst b; exact ⟨_,_,_,com.b2⟩
    by_cases h3 : b = 3; · subst b; exact ⟨_,_,_,com.b3⟩
    by_cases h4 : b = 4; · subst b; exact ⟨_,_,_,com.b4⟩
    by_cases hloc : 5 ≤ b ∧ b < 25
    · let j : Usize := UScalar.ofNatCore (b - 5) (by scalar_tac)
      have st' := (com.localSteps j (by change b - 5 < 20; omega)).2.1
      rw [show 5 + j.val = b by change 5 + (b - 5) = b; omega] at st'
      exact ⟨_,_,_,st'⟩
    by_cases h25 : b = 25; · subst b; exact ⟨_,_,_,com.b25⟩
    by_cases h26 : b = 26; · subst b; exact ⟨_,_,_,com.b26⟩
    by_cases h27 : b = 27; · subst b; exact ⟨_,_,_,recT.b27⟩
    by_cases h28 : b = 28; · subst b; exact ⟨_,_,_,recT.b28⟩
    by_cases h29 : b = 29; · subst b; exact ⟨_,_,_,recT.b29⟩
    by_cases h30 : b = 30; · subst b; exact ⟨_,_,_,recT.b30⟩
    by_cases h31 : b = 31; · subst b; exact ⟨_,_,_,recT.b31⟩
    by_cases h32 : b = 32; · subst b; exact ⟨_,_,_,recT.b32⟩
    by_cases h33 : b = 33; · subst b; exact ⟨_,_,_,app.b33⟩
    by_cases happ : 34 ≤ b ∧ b < 54
    · have st' := app.levels (b - 34) (by omega)
      rw [show 34 + (b - 34) = b by omega] at st'
      split at st' <;> exact ⟨_,_,_,st'.1⟩
    · let j : Usize := UScalar.ofNatCore (b - 54) (by scalar_tac)
      have st' := (com.upperSteps j (by change b - 54 < 3; omega)).2.1
      rw [show 54 + j.val = b by change 54 + (b - 54) = b; omega] at st'
      exact ⟨_,_,_,st'⟩
  · intro b hb i hi
    let c : Fin 24 := ⟨i,hi⟩
    have ceq : i = c.val := rfl
    unfold initialD1 Payment.node fixedD1 Payment.note
    by_cases h4 : b = 4
    · subst b
      simp only [show 4 ≤ 4 ∧ 4 < 25 ∨ 33 ≤ 4 ∧ 4 < 57 by decide,ite_true]
      by_cases h10 : 10 ≤ i ∧ i < 20; · rw [ite_eq_left h10]
      by_cases h22 : i = 22; · rw [ite_eq_right h10,ite_eq_left h22]
      rw [ite_eq_right h10,ite_eq_right h22,ceq,cellInit D (by decide) com.b4 c,pairInit_val]
      split_ifs <;> first | omega | simp [embed_nat,map_ofNat]
    by_cases h33 : b = 33
    · subst b
      simp only [show 4 ≤ 33 ∧ 33 < 25 ∨ 33 ≤ 33 ∧ 33 < 57 by decide,ite_true,
        show (33 : Nat) ≠ 4 by decide,ite_false,show st.transfer = true from hTrans]
      by_cases h10 : 10 ≤ i ∧ i < 20; · rw [ite_eq_left h10]
      by_cases h22 : i = 22
      · rw [ite_eq_right h10,ite_eq_left h22,ceq,cellInit D (by decide) app.b33 c,pairInit_val]
        simp [show ¬(c.val < 10) by omega,show ¬(c.val < 20) by omega,show c.val = 22 by omega]
      rw [ite_eq_right h10,ite_eq_right h22,ceq,cellInit D (by decide) app.b33 c,pairInit_val]
      split_ifs <;> first | omega | simp [embed_nat,map_ofNat]
    by_cases hnode : (4 ≤ b ∧ b < 25) ∨ (33 ≤ b ∧ b < 57)
    · rw [ite_eq_left hnode,ite_eq_right h4,ite_eq_right h33]
      by_cases h10 : 10 ≤ i ∧ i < 20; · rw [ite_eq_left h10]
      rw [ite_eq_right h10,ceq]
      by_cases hloc : 5 ≤ b ∧ b < 25
      · let j : Usize := UScalar.ofNatCore (b - 5) (by scalar_tac)
        have st' := (com.localSteps j (by change b - 5 < 20; omega)).2.1
        rw [show 5 + j.val = b by change 5 + (b - 5) = b; omega] at st'
        exact nodeInitialEq D hb st' c h10
      by_cases happ : 34 ≤ b ∧ b < 54
      · have st' := app.levels (b - 34) (by omega)
        rw [show 34 + (b - 34) = b by omega] at st'
        split at st' <;> exact nodeInitialEq D hb st'.1 c h10
      · let j : Usize := UScalar.ofNatCore (b - 54) (by scalar_tac)
        have st' := (com.upperSteps j (by change b - 54 < 3; omega)).2.1
        rw [show 54 + j.val = b by change 54 + (b - 54) = b; omega] at st'
        exact nodeInitialEq D hb st' c h10
    · rw [ite_eq_right hnode]
      by_cases h0 : b = 0
      · subst b; simp only [true_or,or_true,ite_true,ceq]
        exact spongeInitialEq D (by decide) com.b0 c
      by_cases h1 : b = 1
      · subst b; simp only [or_true,true_or,ite_true,
          show (1 : Nat) ≠ 0 by decide,show (1 : Nat) ≠ 25 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) com.b1 c
      by_cases h3 : b = 3
      · subst b; simp only [or_true,true_or,ite_true,
          show (3 : Nat) ≠ 0 by decide,show (3 : Nat) ≠ 25 by decide,show (3 : Nat) ≠ 1 by decide,
          show (3 : Nat) ≠ 30 by decide,show (3 : Nat) ≠ 27 by decide,ite_false,false_or,and_false,ceq]
        exact zeroInitialEq D (by decide) com.b3 c
      by_cases h25 : b = 25
      · subst b; simp only [or_true,ite_true,show (25 : Nat) ≠ 0 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) com.b25 c
      by_cases h27 : b = 27
      · subst b; simp only [show st.transfer = true from hTrans,and_self,or_true,true_or,ite_true,
          show (27 : Nat) ≠ 0 by decide,show (27 : Nat) ≠ 25 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) recT.b27 c
      by_cases h30 : b = 30
      · subst b; simp only [or_true,true_or,ite_true,
          show (30 : Nat) ≠ 0 by decide,show (30 : Nat) ≠ 25 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) recT.b30 c
      · rw [ite_eq_right (by simp only [show st.transfer = true from hTrans,Bool.true_eq_false,false_and,true_and,or_false]; omega)]
  · intro b hb k hk h24
    by_cases h29 : b = 29
    · subst b
      rw [rateDomainEq D (by decide) recT.b29 com.zt 0x41530007 (fun _ _ => rfl) k h24]
      unfold domainWord V2Model.FG.domain
      by_cases hk0 : k = 0 <;> simp [hk0,embed_nat,map_ofNat]
    by_cases h32 : b = 32
    · subst b
      rw [rateDomainEq D (by decide) recT.b32 com.zt 0x41530008 (fun _ _ => rfl) k h24]
      unfold domainWord V2Model.FG.domain
      by_cases hk0 : k = 0 <;> simp [hk0,show st.transfer = true from hTrans,embed_nat,map_ofNat]
    have dwZero : domainWord st b k = 0 := by unfold domainWord; simp [h29,h32]
    rw [dwZero,map_zero,sub_zero]
    unfold chunk fixed Payment.node at hk
    by_cases h0 : b = 0; · subst b; simp at hk; exact rateZeroTail D (by decide) com.b0 com.zt 10 (fun _ h _ => ite_eq_right (by omega)) k hk h24
    by_cases h2 : b = 2; · subst b; simp at hk; exact rateZeroTail D (by decide) com.b2 com.zt 8 (fun _ h _ => ite_eq_right (by omega)) k hk h24
    by_cases h3 : b = 3; · subst b; exact rateZeroTail D (by decide) com.b3 com.zt 0 (fun _ _ _ => rfl) k (Nat.zero_le _) h24
    by_cases h26 : b = 26; · subst b; simp at hk; exact rateZeroTail D (by decide) com.b26 com.zt 6 (fun _ h _ => ite_eq_right (by omega)) k hk h24
    by_cases h28 : b = 28; · subst b; simp [show st.transfer = true from hTrans] at hk; exact rateZeroTail D (by decide) recT.b28 com.zt 8 (fun _ h _ => ite_eq_right (by omega)) k hk h24
    by_cases h31 : b = 31; · subst b; simp at hk; exact rateZeroTail D (by decide) recT.b31 com.zt 8 (fun _ h _ => ite_eq_right (by omega)) k hk h24
    by_cases hnode : (4 ≤ b ∧ b < 25) ∨ (33 ≤ b ∧ b < 57)
    · have hk10 : 10 ≤ k := by split_ifs at hk <;> first | omega | (exfalso; omega)
      by_cases h4 : b = 4; · subst b; exact leftRateTailEq D (by decide) com.b4 com.zt k hk10 h24
      by_cases h33 : b = 33; · subst b; exact leftRateTailEq D (by decide) app.b33 com.zt k hk10 h24
      by_cases hloc : 5 ≤ b ∧ b < 25
      · let j : Usize := UScalar.ofNatCore (b - 5) (by scalar_tac)
        have st' := (com.localSteps j (by change b - 5 < 20; omega)).2.1
        rw [show 5 + j.val = b by change 5 + (b - 5) = b; omega] at st'
        exact leftRateTailEq D hb st' com.zt k hk10 h24
      by_cases happ : 34 ≤ b ∧ b < 54
      · have st' := app.levels (b - 34) (by omega)
        rw [show 34 + (b - 34) = b by omega] at st'
        split at st' <;> exact leftRateTailEq D hb st'.1 com.zt k hk10 h24
      · let j : Usize := UScalar.ofNatCore (b - 54) (by scalar_tac)
        have st' := (com.upperSteps j (by change b - 54 < 3; omega)).2.1
        rw [show 54 + j.val = b by change 54 + (b - 54) = b; omega] at st'
        exact leftRateTailEq D hb st' com.zt k hk10 h24
    · have hk14 : 14 ≤ k := by
        have : b = 1 ∨ b = 25 ∨ b = 27 ∨ b = 30 := by omega
        rcases this with rfl|rfl|rfl|rfl <;> simp [show st.transfer = true from hTrans] at hk <;> omega
      exact cellTail D hb com.zt k hk14 h24
  · intro b hb o ho hor k
    apply digestAppendBlocks st D t' app eqIdx
      (fun l hl k' => by rw [eqSnap]; exact wordAt_front p.data.frontier l hl k')
      (by rw [eqAfter]; exact funext (digest24_row p.data.nextRoot))
      (fun hc hget => by
        rw [eqAfter] at hget
        have lt : Payment.carry st < (Builder.front p.data.after).val.length := by rw [Array.property]; exact hc
        have h2 : (Builder.front p.data.after).val[Payment.carry st]? = some (Builder.row (p.data.after (Payment.carry st))) := by
          rw [List.getElem?_eq_getElem lt]; simp only [Builder.front,Builder.valArr,List.getElem_ofFn]
        rw [Option.some.inj (hget.symm.trans h2)]; exact funext (digest24_row _))
      b hb o ho hor k
    · intro _
      have st' := com.upperSteps 2#usize (by decide)
      exact blockDigestEq D (by decide) st'.2.1 p.data.anchor
        (by
          have eq1 := st'.2.2
          rw [show (2#usize).val + 1 = 3 by decide,com.upperRoot,eqPubIn] at eq1
          exact eq1.trans (funext (digest24_row p.data.anchor))) k
    · intro _
      exact blockDigestEq D (by decide) com.b26 p.data.nullifier
        (by rw [com.b26Out,eqPubIn]; exact funext (digest24_row p.data.nullifier)) k
    · intro _ _
      exact blockDigestEq D (by decide) recT.b28 p.data.recipient
        (by rw [recT.b28Out,eqPubIn]; exact funext (digest24_row p.data.recipient)) k
    · intro _
      exact blockDigestEq D (by decide) recT.b31 p.data.change
        (by rw [recT.b31Out,eqPubIn]; exact funext (digest24_row p.data.change)) k
  · intro b hb o ho hor i hlo hhi
    unfold scalar
    by_cases hi94 : i = 94
    · rw [ite_eq_left hi94]
      by_cases h44 : 16*b + o = 44
      · rw [ite_eq_left h44,h44,show (44 : Nat) = 16*2 + 12 by decide]; exact noteAssetEq D (by decide) com.b2 p.data.asset eqAsset
      · rw [ite_eq_right h44]
    · rw [ite_eq_right hi94]
      by_cases h508 : 16*b + o = 508 ∨ st.transfer = true ∧ 16*b + o = 460
      · rw [ite_eq_left h508]
        rcases h508 with h508|⟨_,h460⟩
        · rw [h508,show (508 : Nat) = 16*31 + 12 by decide]; exact noteAssetEq D (by decide) recT.b31 p.data.asset eqAsset
        · rw [h460,show (460 : Nat) = 16*28 + 12 by decide]; exact noteAssetEq D (by decide) recT.b28 p.data.asset eqAsset
      · rw [ite_eq_right h508,ite_eq_right (by omega)]

theorem withdrawalBlockEquations (pubIn : WithdrawalPublic24) (x : Construction.Input)
    (ch : Construction.Output) (snap : Snapshot) (lane : U8) (ckpt : U64)
    (h : Withdraw pubIn x ch snap) (p : Wire.PublicPayment)
    (fields : Request.fields (.withdraw pubIn x ch snap lane ckpt) = Request.inputs p)
    (treeOK : Request.correctTree p) (D : Geometry M F G) :
    Construction.Auxiliary.Blocks p.data.toStatement D (made (.withdraw pubIn x ch snap lane ckpt) h) := by
  let st := p.data.toStatement
  have hPub : published (.withdraw pubIn x ch snap lane ckpt) h = unstatement (Builder.pub p) := by
    rw [← statement_roundtrip (published (.withdraw pubIn x ch snap lane ckpt) h),
      Request.builtStatement (.withdraw pubIn x ch snap lane ckpt) h p fields treeOK]
  have hRun := (built (.withdraw pubIn x ch snap lane ckpt) h).1
  obtain ⟨t',after',owner,dCh,pair,chSaltSt,hWd,recW⟩ :=
    withdrawalSlots pubIn x ch snap lane ckpt h
  have eqPair := core.result.Result.Ok.inj (Result.ok_injective (hRun.symm.trans hWd))
  have eqT : made (.withdraw pubIn x ch snap lane ckpt) h = t' := congrArg Prod.fst eqPair
  have eqPub : published (.withdraw pubIn x ch snap lane ckpt) h =
      ⟨.Withdrawal pubIn,⟨snap,after',lane,ckpt⟩⟩ := congrArg Prod.snd eqPair
  have hEqPub' : ⟨.Withdrawal pubIn,⟨snap,after',lane,ckpt⟩⟩ = unstatement (Builder.pub p) :=
    eqPub.symm.trans hPub
  have hTrans : p.data.transfer = false := by
    have hpay := congrArg (fun q : CPublic => q.payment) hEqPub'
    cases ht : p.data.transfer
    · rfl
    · simp [unstatement,Builder.pub,Builder.variant,ht] at hpay
  have eqPubIn : pubIn = ⟨Builder.addr32 p.data.pool,Builder.addr32 p.data.domain,Builder.sequence p,
      Builder.row p.data.anchor,Builder.row p.data.nullifier,Builder.word p.data.asset,
      Builder.word p.data.amount,Builder.addr32 p.data.destination,Builder.row p.data.change,
      Builder.word p.data.fee,Builder.addr32 p.data.payout,Builder.addr32 p.envelope.delivery,Builder.expiry p⟩ := by
    have hpay := congrArg (fun q : CPublic => q.payment) hEqPub'
    simp only [unstatement,Builder.pub,Builder.variant,hTrans,Bool.false_eq_true,ite_false,Builder.withdraw] at hpay
    exact PaymentPublic24.Withdrawal.inj hpay
  have eqSnap : snap = ⟨Builder.addr32 p.data.livePool,Builder.addr32 p.data.liveDomain,
      Builder.counter p,Builder.index p,Builder.row p.data.current,Builder.front p.data.frontier⟩ := by
    have hs := congrArg (fun q : CPublic => q.transition.live_snapshot) hEqPub'
    simp only [unstatement,Builder.pub] at hs; exact hs
  have eqAfter : after' = ⟨Builder.after p,Builder.row p.data.nextRoot,Builder.front p.data.after⟩ := by
    have ha := congrArg (fun q : CPublic => q.transition.candidate_afterstate) hEqPub'
    simp only [unstatement,Builder.pub] at ha; exact ha
  have eqIdx : snap.next_pair_index.val = st.appendIndex := by rw [eqSnap]; rfl
  have eqAsset : (pubIn.asset_id.val : M24) = p.data.asset := by rw [eqPubIn]; exact ZMod.natCast_zmod_val p.data.asset
  rw [eqT]
  have com := recW.common
  have app := recW.app
  apply checkAllBlocks st D t'
  · intro b hb
    by_cases h0 : b = 0; · subst b; exact ⟨_,_,_,com.b0⟩
    by_cases h1 : b = 1; · subst b; exact ⟨_,_,_,com.b1⟩
    by_cases h2 : b = 2; · subst b; exact ⟨_,_,_,com.b2⟩
    by_cases h3 : b = 3; · subst b; exact ⟨_,_,_,com.b3⟩
    by_cases h4 : b = 4; · subst b; exact ⟨_,_,_,com.b4⟩
    by_cases hloc : 5 ≤ b ∧ b < 25
    · let j : Usize := UScalar.ofNatCore (b - 5) (by scalar_tac)
      have st' := (com.localSteps j (by change b - 5 < 20; omega)).2.1
      rw [show 5 + j.val = b by change 5 + (b - 5) = b; omega] at st'
      exact ⟨_,_,_,st'⟩
    by_cases h25 : b = 25; · subst b; exact ⟨_,_,_,com.b25⟩
    by_cases h26 : b = 26; · subst b; exact ⟨_,_,_,com.b26⟩
    by_cases h27 : b = 27; · subst b; exact ⟨_,_,_,recW.b27⟩
    by_cases h28 : b = 28; · subst b; exact ⟨_,_,_,recW.b28⟩
    by_cases h29 : b = 29; · subst b; exact ⟨_,_,_,recW.b29⟩
    by_cases h30 : b = 30; · subst b; exact ⟨_,_,_,recW.b30⟩
    by_cases h31 : b = 31; · subst b; exact ⟨_,_,_,recW.b31⟩
    by_cases h32 : b = 32; · subst b; exact ⟨_,_,_,recW.b32⟩
    by_cases h33 : b = 33; · subst b; exact ⟨_,_,_,app.b33⟩
    by_cases happ : 34 ≤ b ∧ b < 54
    · have st' := app.levels (b - 34) (by omega)
      rw [show 34 + (b - 34) = b by omega] at st'
      split at st' <;> exact ⟨_,_,_,st'.1⟩
    · let j : Usize := UScalar.ofNatCore (b - 54) (by scalar_tac)
      have st' := (com.upperSteps j (by change b - 54 < 3; omega)).2.1
      rw [show 54 + j.val = b by change 54 + (b - 54) = b; omega] at st'
      exact ⟨_,_,_,st'⟩
  · intro b hb i hi
    let c : Fin 24 := ⟨i,hi⟩
    have ceq : i = c.val := rfl
    unfold initialD1 Payment.node fixedD1 Payment.note
    by_cases h4 : b = 4
    · subst b
      simp only [show 4 ≤ 4 ∧ 4 < 25 ∨ 33 ≤ 4 ∧ 4 < 57 by decide,ite_true]
      by_cases h10 : 10 ≤ i ∧ i < 20; · rw [ite_eq_left h10]
      by_cases h22 : i = 22; · rw [ite_eq_right h10,ite_eq_left h22]
      rw [ite_eq_right h10,ite_eq_right h22,ceq,cellInit D (by decide) com.b4 c,pairInit_val]
      split_ifs <;> first | omega | simp [embed_nat,map_ofNat]
    by_cases h33 : b = 33
    · subst b
      simp only [show 4 ≤ 33 ∧ 33 < 25 ∨ 33 ≤ 33 ∧ 33 < 57 by decide,ite_true,
        show (33 : Nat) ≠ 4 by decide,ite_false,show st.transfer = false from hTrans,Bool.false_eq_true]
      by_cases h10 : 10 ≤ i ∧ i < 20
      · rw [ite_eq_left h10,ceq,cellInit D (by decide) app.b33 c,pairInit_val]
        simp only [show ¬(c.val < 10) by omega,ite_false,show c.val < 20 by omega,ite_true,zeroWords_val,map_zero,sub_zero]
      by_cases h22 : i = 22
      · rw [ite_eq_right h10,ite_eq_left h22,ceq,cellInit D (by decide) app.b33 c,pairInit_val]
        simp [show ¬(c.val < 10) by omega,show ¬(c.val < 20) by omega,show c.val = 22 by omega]
      rw [ite_eq_right h10,ite_eq_right h22,ceq,cellInit D (by decide) app.b33 c,pairInit_val]
      split_ifs <;> first | omega | simp [embed_nat,map_ofNat]
    by_cases hnode : (4 ≤ b ∧ b < 25) ∨ (33 ≤ b ∧ b < 57)
    · rw [ite_eq_left hnode,ite_eq_right h4,ite_eq_right h33]
      by_cases h10 : 10 ≤ i ∧ i < 20; · rw [ite_eq_left h10]
      rw [ite_eq_right h10,ceq]
      by_cases hloc : 5 ≤ b ∧ b < 25
      · let j : Usize := UScalar.ofNatCore (b - 5) (by scalar_tac)
        have st' := (com.localSteps j (by change b - 5 < 20; omega)).2.1
        rw [show 5 + j.val = b by change 5 + (b - 5) = b; omega] at st'
        exact nodeInitialEq D hb st' c h10
      by_cases happ : 34 ≤ b ∧ b < 54
      · have st' := app.levels (b - 34) (by omega)
        rw [show 34 + (b - 34) = b by omega] at st'
        split at st' <;> exact nodeInitialEq D hb st'.1 c h10
      · let j : Usize := UScalar.ofNatCore (b - 54) (by scalar_tac)
        have st' := (com.upperSteps j (by change b - 54 < 3; omega)).2.1
        rw [show 54 + j.val = b by change 54 + (b - 54) = b; omega] at st'
        exact nodeInitialEq D hb st' c h10
    · rw [ite_eq_right hnode]
      by_cases h0 : b = 0
      · subst b; simp only [true_or,or_true,ite_true,ceq]
        exact spongeInitialEq D (by decide) com.b0 c
      by_cases h1 : b = 1
      · subst b; simp only [or_true,true_or,ite_true,
          show (1 : Nat) ≠ 0 by decide,show (1 : Nat) ≠ 25 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) com.b1 c
      by_cases h3 : b = 3
      · subst b; simp only [or_true,true_or,ite_true,
          show (3 : Nat) ≠ 0 by decide,show (3 : Nat) ≠ 25 by decide,show (3 : Nat) ≠ 1 by decide,
          show (3 : Nat) ≠ 30 by decide,show st.transfer = false from hTrans,Bool.false_eq_true,
          ite_false,false_or,false_and,ceq]
        exact zeroInitialEq D (by decide) com.b3 c
      by_cases h25 : b = 25
      · subst b; simp only [or_true,ite_true,show (25 : Nat) ≠ 0 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) com.b25 c
      by_cases h27 : b = 27
      · subst b; simp only [show st.transfer = false from hTrans,Bool.false_eq_true,true_and,or_true,true_or,
          ite_true,show (27 : Nat) ≠ 0 by decide,show (27 : Nat) ≠ 25 by decide,show (27 : Nat) ≠ 1 by decide,
          show (27 : Nat) ≠ 30 by decide,ite_false,false_and,false_or,ceq]
        exact zeroInitialEq D (by decide) recW.b27 c
      by_cases h28 : b = 28
      · subst b; simp only [show st.transfer = false from hTrans,Bool.false_eq_true,true_and,or_true,true_or,
          ite_true,show (28 : Nat) ≠ 0 by decide,show (28 : Nat) ≠ 25 by decide,show (28 : Nat) ≠ 1 by decide,
          show (28 : Nat) ≠ 30 by decide,ite_false,false_and,false_or,ceq]
        exact zeroInitialEq D (by decide) recW.b28 c
      by_cases h30 : b = 30
      · subst b; simp only [or_true,true_or,ite_true,
          show (30 : Nat) ≠ 0 by decide,show (30 : Nat) ≠ 25 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) recW.b30 c
      by_cases h32 : b = 32
      · subst b; simp only [show st.transfer = false from hTrans,Bool.false_eq_true,true_and,or_true,true_or,
          ite_true,show (32 : Nat) ≠ 0 by decide,show (32 : Nat) ≠ 25 by decide,show (32 : Nat) ≠ 1 by decide,
          show (32 : Nat) ≠ 30 by decide,ite_false,false_and,false_or,ceq]
        exact zeroInitialEq D (by decide) recW.b32 c
      · rw [ite_eq_right (by simp only [show st.transfer = false from hTrans,Bool.false_eq_true,false_and,true_and,or_false]; omega)]
  · intro b hb k hk h24
    by_cases h29 : b = 29
    · subst b
      rw [rateDomainEq D (by decide) recW.b29 com.zt 0x41530007 (fun _ _ => rfl) k h24]
      unfold domainWord V2Model.FG.domain
      by_cases hk0 : k = 0 <;> simp [hk0,embed_nat,map_ofNat]
    have dwZero : domainWord st b k = 0 := by unfold domainWord; simp [h29,show st.transfer = false from hTrans]
    rw [dwZero,map_zero,sub_zero]
    unfold chunk fixed Payment.node at hk
    by_cases h0 : b = 0; · subst b; simp at hk; exact rateZeroTail D (by decide) com.b0 com.zt 10 (fun _ h _ => ite_eq_right (by omega)) k hk h24
    by_cases h2 : b = 2; · subst b; simp at hk; exact rateZeroTail D (by decide) com.b2 com.zt 8 (fun _ h _ => ite_eq_right (by omega)) k hk h24
    by_cases h3 : b = 3; · subst b; exact rateZeroTail D (by decide) com.b3 com.zt 0 (fun _ _ _ => rfl) k (Nat.zero_le _) h24
    by_cases h26 : b = 26; · subst b; simp at hk; exact rateZeroTail D (by decide) com.b26 com.zt 6 (fun _ h _ => ite_eq_right (by omega)) k hk h24
    by_cases h27 : b = 27; · subst b; exact rateZeroTail D (by decide) recW.b27 com.zt 0 (fun _ _ _ => rfl) k (Nat.zero_le _) h24
    by_cases h28 : b = 28; · subst b; exact rateZeroTail D (by decide) recW.b28 com.zt 0 (fun _ _ _ => rfl) k (Nat.zero_le _) h24
    by_cases h31 : b = 31; · subst b; simp at hk; exact rateZeroTail D (by decide) recW.b31 com.zt 8 (fun _ h _ => ite_eq_right (by omega)) k hk h24
    by_cases h32 : b = 32; · subst b; exact rateZeroTail D (by decide) recW.b32 com.zt 0 (fun _ _ _ => rfl) k (Nat.zero_le _) h24
    by_cases hnode : (4 ≤ b ∧ b < 25) ∨ (33 ≤ b ∧ b < 57)
    · have hk10 : 10 ≤ k := by split_ifs at hk <;> first | omega | (exfalso; omega)
      by_cases h4 : b = 4; · subst b; exact leftRateTailEq D (by decide) com.b4 com.zt k hk10 h24
      by_cases h33 : b = 33; · subst b; exact leftRateTailEq D (by decide) app.b33 com.zt k hk10 h24
      by_cases hloc : 5 ≤ b ∧ b < 25
      · let j : Usize := UScalar.ofNatCore (b - 5) (by scalar_tac)
        have st' := (com.localSteps j (by change b - 5 < 20; omega)).2.1
        rw [show 5 + j.val = b by change 5 + (b - 5) = b; omega] at st'
        exact leftRateTailEq D hb st' com.zt k hk10 h24
      by_cases happ : 34 ≤ b ∧ b < 54
      · have st' := app.levels (b - 34) (by omega)
        rw [show 34 + (b - 34) = b by omega] at st'
        split at st' <;> exact leftRateTailEq D hb st'.1 com.zt k hk10 h24
      · let j : Usize := UScalar.ofNatCore (b - 54) (by scalar_tac)
        have st' := (com.upperSteps j (by change b - 54 < 3; omega)).2.1
        rw [show 54 + j.val = b by change 54 + (b - 54) = b; omega] at st'
        exact leftRateTailEq D hb st' com.zt k hk10 h24
    · have hk14 : 14 ≤ k := by
        have : b = 1 ∨ b = 25 ∨ b = 30 := by omega
        rcases this with rfl|rfl|rfl <;> simp [show st.transfer = false from hTrans] at hk <;> omega
      exact cellTail D hb com.zt k hk14 h24
  · intro b hb o ho hor k
    apply digestAppendBlocks st D t' app eqIdx
      (fun l hl k' => by rw [eqSnap]; exact wordAt_front p.data.frontier l hl k')
      (by rw [eqAfter]; exact funext (digest24_row p.data.nextRoot))
      (fun hc hget => by
        rw [eqAfter] at hget
        have lt : Payment.carry st < (Builder.front p.data.after).val.length := by rw [Array.property]; exact hc
        have h2 : (Builder.front p.data.after).val[Payment.carry st]? = some (Builder.row (p.data.after (Payment.carry st))) := by
          rw [List.getElem?_eq_getElem lt]; simp only [Builder.front,Builder.valArr,List.getElem_ofFn]
        rw [Option.some.inj (hget.symm.trans h2)]; exact funext (digest24_row _))
      b hb o ho hor k
    · intro _
      have st' := com.upperSteps 2#usize (by decide)
      exact blockDigestEq D (by decide) st'.2.1 p.data.anchor
        (by
          have eq1 := st'.2.2
          rw [show (2#usize).val + 1 = 3 by decide,com.upperRoot,eqPubIn] at eq1
          exact eq1.trans (funext (digest24_row p.data.anchor))) k
    · intro _
      exact blockDigestEq D (by decide) com.b26 p.data.nullifier
        (by rw [com.b26Out,eqPubIn]; exact funext (digest24_row p.data.nullifier)) k
    · intro _ ht; exact absurd ht (by rw [hTrans]; decide)
    · intro _
      exact blockDigestEq D (by decide) recW.b31 p.data.change
        (by rw [recW.b31Out,eqPubIn]; exact funext (digest24_row p.data.change)) k
  · intro b hb o ho hor i hlo hhi
    unfold scalar
    by_cases hi94 : i = 94
    · rw [ite_eq_left hi94]
      by_cases h44 : 16*b + o = 44
      · rw [ite_eq_left h44,h44,show (44 : Nat) = 16*2 + 12 by decide]; exact noteAssetEq D (by decide) com.b2 p.data.asset eqAsset
      · rw [ite_eq_right h44]
    · rw [ite_eq_right hi94]
      by_cases h508 : 16*b + o = 508 ∨ st.transfer = true ∧ 16*b + o = 460
      · rw [ite_eq_left h508]
        rcases h508 with h508|⟨htr,_⟩
        · rw [h508,show (508 : Nat) = 16*31 + 12 by decide]; exact noteAssetEq D (by decide) recW.b31 p.data.asset eqAsset
        · exact absurd htr (by rw [hTrans]; decide)
      · rw [ite_eq_right h508,ite_eq_right (by omega)]

theorem madeBlockEquations (a : Args) (h : ValidInput a) (p : Wire.PublicPayment)
    (fields : Request.fields a = Request.inputs p) (treeOK : Request.correctTree p)
    (D : Geometry M F G) :
    Construction.Auxiliary.Blocks p.data.toStatement D (made a h) := by
  cases a with
  | send pubIn x rec ch snap lane ckpt =>
    exact transferBlockEquations pubIn x rec ch snap lane ckpt h p fields treeOK D
  | withdraw pubIn x ch snap lane ckpt =>
    exact withdrawalBlockEquations pubIn x ch snap lane ckpt h p fields treeOK D

#print axioms emptyRoots_eq
#print axioms carry_spec
#print axioms checkAllBlocks
#print axioms transferBlockEquations
#print axioms withdrawalBlockEquations
#print axioms madeBlockEquations
end V2.ClientProof.Round
