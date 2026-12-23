import PhysicalBlock
noncomputable section
namespace V2.ClientProof.Round
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical fullRound24 internalRound24 intRc24 extRc24)
open V2.ClientProof.Matrix (Rate Aux States)
open V2.ClientProof (Words)
open AspisV2Client aspis_statement.pool_v1.f5w24_trace
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option pp.maxSteps 140

def ZeroTails (t : CTrace) :=
  ∀ b < 57, ∀ c, 14 ≤ c → c < 24 → peek t.state c (16*b + 12) = some 0#u32

def PreservedLow (t u : CTrace) :=
  ∀ c j, j < 912 → peek u.state c j = peek t.state c j ∧ peek u.aux c j = peek t.aux c j

def PreservedBlocks (t u : CTrace) (S : Nat → Prop) : Prop :=
  ∀ b < 57, ¬S b →
    (∀ j < 13, ∀ c < 24, peek u.state c (16*b + j) = peek t.state c (16*b + j)) ∧
    (∀ j < 4, ∀ c < 3, peek u.aux c (16*b + 2 + j) = peek t.aux c (16*b + 2 + j))

def PathPreserved (t u : CTrace) (P : Nat → Prop) : Prop :=
  ∀ i < 24, ¬P i → ∀ c < 24,
    peek u.state c (913+4*i) = peek t.state c (913+4*i) ∧
    peek u.state c (914+4*i) = peek t.state c (914+4*i)

def Slot (t : CTrace) (b : Nat) (s : State24) (r : Nat → M24) (z : State24) : Prop :=
  ∃ rate : Rate, (∀ j < 14, wordAt rate.val j = r j) ∧ Stored t (16*b) s rate z

def PathRow (t : CTrace) (i : Nat) (bit : U32) (x y z : Words) : Prop :=
  peek t.state 0 (913+4*i) = some bit ∧
  (∀ j < 10, peek t.state (1+j) (913+4*i) = x.val[j]?) ∧
  (∀ j < 10, peek t.state j (914+4*i) = y.val[j]?) ∧
  (∀ j < 10, peek t.state (10+j) (914+4*i) = z.val[j]?)

theorem xor_twelve (b : Nat) : (16*b) ^^^ 12 = 16*b + 12 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,show 16*b = b <<< 4 by omega,
    Nat.shiftLeft_add_eq_or_of_lt (by decide : 12 < 2^4),Nat.testBit_or]
  by_cases h : i < 4
  · simp [Nat.testBit_shiftLeft,show ¬4 ≤ i by omega]
  · have z : Nat.testBit 12 i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by decide : 12 < 2^4) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [z]

theorem readAuxCell (D : Geometry M F G) (t : CTrace) (c r : Nat)
    (hc : c < 3) (hr : r < 1024) (x : U32) (e : peek t.aux c r = some x) :
    cell (Construction.matrix D t) r (24+c) = (x.val : F) := by
  have len : c < t.aux.val.length := by rw [t.aux.property]; exact hc
  simp only [peek,List.getElem?_eq_getElem len,Option.bind_some] at e
  unfold Construction.matrix
  rw [Coupling.R3.Witness.orderedCell _ _ r (24+c) hr (by omega)]
  simp only [actual,words,clientColumn,dite_eq_right (show ¬24+c < 24 by omega),
    show 24+c-24 = c by omega,List.getElem?_map,e,Option.map_some,Option.getD_some,map_natCast]

theorem stateRow_represents (D : Geometry M F G) (t : CTrace) (rows : States) (b j : Nat)
    (hb : b < 57) (hj : j < 12)
    (h : ∀ c < 24, peek t.state c (16*b + j) = (stateWords rows j)[c]?) :
    Represents (cell (Construction.matrix D t) (16*b + j)) (value rows j) := by
  intro i
  let st := rows.val[j]?.getD Construction.zeroState
  have lt : i.val < st.val.length := by rw [st.property]; exact i.isLt
  have get : peek t.state i.val (16*b + j) = some (st.val[i.val]'lt) := by
    rw [h i.val i.isLt,stateWords,List.getElem?_eq_getElem lt]
  rw [Construction.readCell D t i.val (16*b + j) i.isLt (by omega) _ get]
  exact (map_natCast embed _).symm

theorem auxRow_match (D : Geometry M F G) (t : CTrace) (aux : Aux) (b o : Nat)
    (hb : b < 57) (lo : 2 ≤ o) (hi : o ≤ 5)
    (h : ∀ j < 4, ∀ c < 3, peek t.aux c (16*b + 2 + j) = (auxWords aux j)[c]?) :
    MatchAux (cell (Construction.matrix D t) (16*b + o)) (extras aux o) := by
  intro c
  let tr := triple aux (o-2)
  have lt : c.val < tr.val.length := by rw [tr.property]; exact c.isLt
  have get : peek t.aux c.val (16*b + o) = some (tr.val[c.val]'lt) := by
    have eq : 16*b + 2 + (o-2) = 16*b + o := by omega
    rw [← eq,h (o-2) (by omega) c.val c.isLt,auxWords,List.getElem?_eq_getElem lt]
  rw [readAuxCell D t c.val (16*b + o) c.isLt (by omega) _ get,extras,
    ite_eq_right (show ¬o < 2 by omega)]
  have lt' : c.val < (triple aux (o-2)).val.length := lt
  simp only [wordAt,List.getElem?_eq_getElem lt',Option.getD_some,map_natCast,tr]

theorem rateRow_match (D : Geometry M F G) (t : CTrace) (rate : Rate) (b : Nat)
    (hb : b < 57) (h : ∀ c < 14, peek t.state c (16*b + 12) = rate.val[c]?) :
    MatchRate (cell (Construction.matrix D t) (16*b + 12)) rate := by
  intro c hc
  have lt : c < rate.val.length := by rw [rate.property]; exact hc
  have get : peek t.state c (16*b + 12) = some (rate.val[c]'lt) := by
    rw [h c hc,List.getElem?_eq_getElem lt]
  rw [Construction.readCell D t c (16*b + 12) (by omega) (by omega) _ get]
  simp only [wordAt,List.getElem?_eq_getElem lt,Option.getD_some,map_natCast]

/-- One symbolic lemma establishing all Poseidon2 AIR constraints across every
round offset `o < 11` and every packed lane `j < 7` of any stored block `b < 57`. -/
theorem slotPoseidon (D : Geometry M F G) (t : CTrace) (b : Nat)
    (s : State24) (r : Nat → M24) (z : State24) (hb : b < 57) (hs : Slot t b s r z)
    (o : Nat) (ho : o < 11) (j : Nat) :
    Payment.poseidon (16*b + o)
      (cell (Construction.matrix D t) (16*b + o))
      (cell (Construction.matrix D t) (16*b + o + 1))
      (cell (Construction.matrix D t) ((16*b + o) ^^^ 12)) j = 0 := by
  obtain ⟨rate,_,⟨rows,aux,hist,hrows,haux⟩,hinput⟩ := hs
  have rem : (16*b + o) % 16 = o := by omega
  apply packed (16*b + o) (by rw [rem]; exact hist.good o ho)
  · exact stateRow_represents D t rows b o hb (by omega) (hrows o (by omega))
  · exact stateRow_represents D t rows b (o+1) hb (by omega) (hrows (o+1) (by omega))
  · intro zero
    have ez : o = 0 := by omega
    subst o
    rw [Nat.add_zero,xor_twelve]
    exact rateRow_match D t rate b hb hinput
  · intro lo hi
    rw [rem] at lo hi
    exact auxRow_match D t aux b o hb lo hi haux

theorem actualInit {t : CTrace} {b : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (hs : Slot t b s r z) (c : Fin 24) :
    actual t (Fin.ofNat 27 c.val) (Fin.ofNat 1024 (16*b)) = s c := by
  obtain ⟨rate,_,⟨rows,aux,hist,hrows,_⟩,_⟩ := hs
  let st := rows.val[0]?.getD Construction.zeroState
  have lt : c.val < st.val.length := by rw [st.property]; exact c.isLt
  have get : Construction.read t.state c.val (16*b) = some (st.val[c.val]'lt) := by
    have h0 := hrows 0 (by decide) c.val c.isLt
    rw [Nat.add_zero,stateWords] at h0
    exact h0.trans (List.getElem?_eq_getElem lt)
  rw [Construction.Auxiliary.stored t c.val (16*b) c.isLt (by omega) _ get]
  exact congrFun hist.init c

theorem actualOut {t : CTrace} {b : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (hs : Slot t b s r z) (c : Fin 24) :
    actual t (Fin.ofNat 27 c.val) (Fin.ofNat 1024 (16*b + 11)) = z c := by
  obtain ⟨rate,_,⟨rows,aux,hist,hrows,_⟩,_⟩ := hs
  let st := rows.val[11]?.getD Construction.zeroState
  have lt : c.val < st.val.length := by rw [st.property]; exact c.isLt
  have get : Construction.read t.state c.val (16*b + 11) = some (st.val[c.val]'lt) := by
    have h11 := hrows 11 (by decide) c.val c.isLt
    rw [stateWords] at h11
    exact h11.trans (List.getElem?_eq_getElem lt)
  rw [Construction.Auxiliary.stored t c.val (16*b + 11) c.isLt (by omega) _ get]
  exact congrFun hist.last c

theorem actualRate {t : CTrace} {b : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (hs : Slot t b s r z) (c : Nat) (hc : c < 14) :
    actual t (Fin.ofNat 27 c) (Fin.ofNat 1024 (16*b + 12)) = r c := by
  obtain ⟨rate,er,_,hinput⟩ := hs
  have lt : c < rate.val.length := by rw [rate.property]; exact hc
  have get : Construction.read t.state c (16*b + 12) = some (rate.val[c]'lt) :=
    (hinput c hc).trans (List.getElem?_eq_getElem lt)
  rw [Construction.Auxiliary.stored t c (16*b + 12) (by omega) (by omega) _ get,← er c hc]
  simp only [wordAt,List.getElem?_eq_getElem lt,Option.getD_some]
  rfl

theorem actualTail {t : CTrace} {b : Nat} (hb : b < 57) (zt : ZeroTails t)
    (c : Nat) (lo : 14 ≤ c) (hi : c < 24) :
    actual t (Fin.ofNat 27 c) (Fin.ofNat 1024 (16*b + 12)) = 0 := by
  rw [Construction.Auxiliary.stored t c (16*b + 12) hi (by omega) 0#u32 (zt b hb c lo hi)]
  rfl

theorem cell_eq_actual (D : Geometry M F G) (t : CTrace) (c r : Nat) (hc : c < 27) (hr : r < 1024) :
    cell (Construction.matrix D t) r c = embed (actual t (Fin.ofNat 27 c) (Fin.ofNat 1024 r)) := by
  unfold Construction.matrix
  rw [Coupling.R3.Witness.orderedCell _ _ r c hr hc]
  have e : actual t ⟨c,hc⟩ ⟨r,hr⟩ = actual t (Fin.ofNat 27 c) (Fin.ofNat 1024 r) := by
    simp [Fin.ofNat,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hr]
  rw [e]
  have hom (x : M) : D.b x = embed x := by
    rw [← ZMod.natCast_zmod_val x,map_natCast,show embed (x.val : M) = (x.val : F) from map_natCast embed x.val]
  exact hom _

theorem cellInit (D : Geometry M F G) {t : CTrace} {b : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (hs : Slot t b s r z) (c : Fin 24) :
    cell (Construction.matrix D t) (16*b) c.val = embed (s c) := by
  rw [cell_eq_actual D t c.val (16*b) (by omega) (by omega),actualInit hb hs c]

theorem cellOut (D : Geometry M F G) {t : CTrace} {b : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (hs : Slot t b s r z) (c : Fin 24) :
    cell (Construction.matrix D t) (16*b + 11) c.val = embed (z c) := by
  rw [cell_eq_actual D t c.val (16*b + 11) (by omega) (by omega),actualOut hb hs c]

theorem cellRate (D : Geometry M F G) {t : CTrace} {b : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (hs : Slot t b s r z) (c : Nat) (hc : c < 14) :
    cell (Construction.matrix D t) (16*b + 12) c = embed (r c) := by
  rw [cell_eq_actual D t c (16*b + 12) (by omega) (by omega),actualRate hb hs c hc]

theorem cellTail (D : Geometry M F G) {t : CTrace} {b : Nat}
    (hb : b < 57) (zt : ZeroTails t) (c : Nat) (lo : 14 ≤ c) (hi : c < 24) :
    cell (Construction.matrix D t) (16*b + 12) c = 0 := by
  rw [cell_eq_actual D t c (16*b + 12) (by omega) (by omega),actualTail hb zt c lo hi]
  exact map_zero embed

theorem PreservedBlocks.ofAway {t u : CTrace} {k : Nat} (aw : Away t u (16*k)) :
    PreservedBlocks t u (· = k) := by
  intro b _ ne
  exact ⟨fun j hj c _ => (aw.1 c (16*b + j) (by omega)).1,
    fun j hj c _ => (aw.1 c (16*b + 2 + j) (by omega)).2⟩

theorem PreservedBlocks.ofLow {t u : CTrace} (pl : PreservedLow t u) :
    PreservedBlocks t u (fun _ => False) := by
  intro b hb _
  exact ⟨fun j hj c _ => (pl c (16*b + j) (by omega)).1,
    fun j hj c _ => (pl c (16*b + 2 + j) (by omega)).2⟩

theorem PreservedBlocks.trans {t v u : CTrace} {S₁ S₂ : Nat → Prop}
    (h1 : PreservedBlocks t v S₁) (h2 : PreservedBlocks v u S₂) :
    PreservedBlocks t u (fun b => S₁ b ∨ S₂ b) := by
  intro b hb h
  exact ⟨fun j hj c hc => ((h2 b hb (fun s => h (.inr s))).1 j hj c hc).trans
      ((h1 b hb (fun s => h (.inl s))).1 j hj c hc),
    fun j hj c hc => ((h2 b hb (fun s => h (.inr s))).2 j hj c hc).trans
      ((h1 b hb (fun s => h (.inl s))).2 j hj c hc)⟩

theorem PreservedBlocks.mono {t u : CTrace} {S₁ S₂ : Nat → Prop}
    (h : PreservedBlocks t u S₁) (imp : ∀ b, S₁ b → S₂ b) : PreservedBlocks t u S₂ :=
  fun b hb hn => h b hb (fun s => hn (imp b s))

theorem Slot.preserved {t u : CTrace} {b : Nat} {s z : State24} {r : Nat → M24} {S : Nat → Prop}
    (hb : b < 57) (hs : Slot t b s r z) (pb : PreservedBlocks t u S) (out : ¬S b) :
    Slot u b s r z := by
  obtain ⟨rate,er,⟨rows,aux,hist,hrows,haux⟩,hinput⟩ := hs
  obtain ⟨ps,pa⟩ := pb b hb out
  refine ⟨rate,er,⟨rows,aux,hist,?_,?_⟩,?_⟩
  · intro j hj c hc; rw [ps j (by omega) c hc]; exact hrows j hj c hc
  · intro j hj c hc; rw [pa j hj c hc]; exact haux j hj c hc
  · intro c hc; rw [ps 12 (by decide) c (by omega)]; exact hinput c hc

theorem Slot.away {t u : CTrace} {b k : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (hs : Slot t b s r z) (aw : Away t u (16*k)) (ne : k ≠ b) : Slot u b s r z :=
  hs.preserved hb (PreservedBlocks.ofAway aw) (Ne.symm ne)

theorem Slot.low {t u : CTrace} {b : Nat} {s z : State24} {r : Nat → M24}
    (hb : b < 57) (hs : Slot t b s r z) (pl : PreservedLow t u) : Slot u b s r z :=
  hs.preserved hb (PreservedBlocks.ofLow pl) id

theorem ZeroTails.away {t u : CTrace} {k : Nat} (zt : ZeroTails t) (aw : Away t u (16*k)) :
    ZeroTails u := by
  intro b hb c lo hi
  by_cases eq : k = b
  · subst eq; rw [aw.2 c lo]; exact zt k hb c lo hi
  · rw [(aw.1 c (16*b + 12) (by omega)).1]; exact zt b hb c lo hi

theorem ZeroTails.low {t u : CTrace} (zt : ZeroTails t) (pl : PreservedLow t u) : ZeroTails u := by
  intro b hb c lo hi
  rw [(pl c (16*b + 12) (by omega)).1]
  exact zt b hb c lo hi

theorem ZeroTails.init {t : CTrace} (h : Trace24.zero = .ok t) : ZeroTails t := by
  obtain ⟨s,e,z⟩ := V2.ClientProof.zero
  cases Result.ok_injective (e.symm.trans h)
  intro b hb c lo hi
  have lt : c < t.state.val.length := by rw [t.state.property]; exact hi
  simp only [peek,List.getElem?_eq_getElem lt,Option.bind_some,
    z _ (List.mem_append_left _ (List.getElem_mem lt)),List.getElem?_replicate,
    show 16*b+12 < 1024 by omega,ite_true]

theorem PathPreserved.ofAway {t u : CTrace} {k : Nat} (hk : k < 57) (aw : Away t u (16*k)) :
    PathPreserved t u (fun _ => False) :=
  fun i _ _ c _ => ⟨(aw.1 c (913+4*i) (by omega)).1,(aw.1 c (914+4*i) (by omega)).1⟩

theorem PathPreserved.trans {t v u : CTrace} {P₁ P₂ : Nat → Prop}
    (h1 : PathPreserved t v P₁) (h2 : PathPreserved v u P₂) :
    PathPreserved t u (fun i => P₁ i ∨ P₂ i) := by
  intro i hi h c hc
  exact ⟨((h2 i hi (fun p => h (.inr p)) c hc).1).trans (h1 i hi (fun p => h (.inl p)) c hc).1,
    ((h2 i hi (fun p => h (.inr p)) c hc).2).trans (h1 i hi (fun p => h (.inl p)) c hc).2⟩

theorem PathPreserved.mono {t u : CTrace} {P₁ P₂ : Nat → Prop}
    (h : PathPreserved t u P₁) (imp : ∀ i, P₁ i → P₂ i) : PathPreserved t u P₂ :=
  fun i hi hn => h i hi (fun p => hn (imp i p))

theorem PathRow.preserved {t u : CTrace} {i : Nat} {bit : U32} {x y z : Words} {P : Nat → Prop}
    (hi : i < 24) (hp : PathRow t i bit x y z) (pp : PathPreserved t u P) (out : ¬P i) :
    PathRow u i bit x y z :=
  ⟨(pp i hi out 0 (by decide)).1.trans hp.1,
    fun j hj => (pp i hi out (1+j) (by omega)).1.trans (hp.2.1 j hj),
    fun j hj => (pp i hi out j (by omega)).2.trans (hp.2.2.1 j hj),
    fun j hj => (pp i hi out (10+j) (by omega)).2.trans (hp.2.2.2 j hj)⟩

theorem PathRow.away {t u : CTrace} {i k : Nat} {bit : U32} {x y z : Words}
    (hi : i < 24) (hk : k < 57) (hp : PathRow t i bit x y z) (aw : Away t u (16*k)) :
    PathRow u i bit x y z :=
  hp.preserved hi (PathPreserved.ofAway hk aw) id

#print axioms slotPoseidon
#print axioms actualInit
#print axioms actualOut
#print axioms actualRate
#print axioms actualTail
end V2.ClientProof.Round
