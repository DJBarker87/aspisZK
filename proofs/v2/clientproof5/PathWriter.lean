import ClientFamilies
noncomputable section
namespace V2.ClientProof.Construction.Auxiliary
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)
open Value
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def Route (a : Grid) (r : Nat) :=
  ∃ b : U32, read a 0 r = some b ∧ b.val ≤ 1 ∧
    ∀ j < 10, ∃ w, read a (1+j) r = some w ∧
      read a (10*b.val+j) (r+1) = some w

structure Region (sel : U32) (a : Grid) : Prop where
  first : read a 0 913 = some sel
  route : ∀ i < 24, Route a (913+4*i)
  pad : ∀ j, 1008 ≤ j → j < 1024 → read a 10 j = some 0#u32

def Tracked (sel : U32) (t : CTrace) := Good t ∧ Region sel t.state

theorem moveRoute {a u : Grid} {r : Nat} (p : Route a r)
    (eq : ∀ c j, r ≤ j → j ≤ r+1 → read u c j = read a c j) : Route u r := by
  unfold Route
  simp only [eq _ r le_rfl (by omega),eq _ (r+1) (by omega) le_rfl]
  exact p

theorem init : ∃ t, Trace24.zero = .ok t ∧ Tracked 0#u32 t := by
  obtain ⟨t,h,g⟩ := Matrix.init
  obtain ⟨s,e,z⟩ := V2.ClientProof.zero
  cases Result.ok_injective (e.symm.trans h)
  have clear (c j : Nat) (hc : c < 24) (hj : j < 1024) : read t.state c j = some 0#u32 := by
    have lt : c < t.state.val.length := by rw [t.state.property]; exact hc
    simp only [read,List.getElem?_eq_getElem lt,Option.bind_some,
      z _ (List.mem_append_left _ (List.getElem_mem lt)),List.getElem?_replicate,hj,ite_true]
  refine ⟨t,e,g,clear _ _ (by decide) (by decide),?_,fun j _ hj => clear _ _ (by decide) hj⟩
  intro i hi
  refine ⟨0#u32,clear _ _ (by decide) (by omega),by decide,?_⟩
  intro j hj
  exact ⟨_,clear _ _ (by omega) (by omega),clear _ _ (by change 10*0+j < 24; omega) (by omega)⟩

variable {sel : U32}

theorem block (t : CTrace) (k : Usize) (s : State) (rate : Rate)
    (ht : Tracked sel t) (room : k.val < 57) (cs : StateCanonical s) (cr : Clean rate.val) :
    ∃ v u, write_permutation_24 t k s rate = .ok (v,u) ∧ Tracked sel u ∧ StateCanonical v ∧
      state24OfArray v = Perm.permute24 (absorb (state24OfArray s) rate.val 0 14) := by
  obtain ⟨v,u,h,⟨⟨g,f⟩,a⟩,p⟩ := Framed.block (before := t) t k s rate
    ⟨⟨ht.1.1,fun _ _ _ => rfl⟩,ht.1.2⟩ room cs cr
  exact ⟨v,u,h,⟨⟨g,a⟩,(f _ _ (by decide)).trans ht.2.first,
    fun i hi => moveRoute (ht.2.route i hi) (fun c j l _ => f c j (by omega)),
    fun j l r => (f _ _ (by omega)).trans (ht.2.pad j l r)⟩,p⟩

def Aligned (b : U32) (x y z : Words) :=
  b.val ≤ 1 ∧ (if b.val = 0 then y else z) = x

def segment (a : Grid) (b : U32) (r n : Nat) :=
  ∀ j < n, ∃ w, read a (1+j) r = some w ∧ read a (10*b.val+j) (r+1) = some w

theorem lanes (a : Grid) (x y z : Words) (b : Usize) (d : U32)
    (g : Fits a) (hx : Clean x.val) (hy : Clean y.val) (hz : Clean z.val) (hb : b.val < 1023)
    (matchWord : Aligned d x y z) (hd : read a 0 b.val = some d) :
    ∃ u, write_path_aux_24_loop ⟨0#usize,10#usize⟩ a x y z b = .ok u ∧ Fits u ∧
      Route u b.val ∧ read u 0 b.val = some d ∧ ∀ c r, r < b.val ∨ b.val+1 < r → read u c r = read a c r := by
  let inv := fun n (v : Grid) => Fits v ∧ read v 0 b.val = some d ∧ segment v d b.val n ∧
    ∀ c r, r < b.val ∨ b.val+1 < r → read v c r = read a c r
  suffices run : ∃ u, write_path_aux_24_loop ⟨0#usize,10#usize⟩ a x y z b = .ok u ∧ inv 10 u by
    obtain ⟨u,e,f,h,j,k⟩ := run
    exact ⟨u,e,f,⟨d,h,matchWord.1,j⟩,h,k⟩
  unfold write_path_aux_24_loop
  refine Decoding.count 10#usize inv id _ a ⟨g,hd,by simp [segment],fun _ _ _ => rfl⟩ ?_ ?_
  · rintro i hi v ⟨gv,bitAt,old,away⟩
    change i.val < 10 at hi
    obtain ⟨r,hr,cr⟩ := pick x i hi
    obtain ⟨s,hs,cs⟩ := pick y i hi
    obtain ⟨t,ht,ct⟩ := pick z i hi
    have row : (Usize.wrapping_add b 1#usize).val = b.val+1 :=
      plus (by change b.val+1 ≤ 1024; omega)
    have c1 : (Usize.wrapping_add 1#usize i).val = 1+i.val :=
      plus (by change 1+i.val ≤ 1024; omega)
    have c2 : (Usize.wrapping_add 10#usize i).val = 10+i.val :=
      plus (by change 10+i.val ≤ 1024; omega)
    obtain ⟨_,_,p,q,g1,h1⟩ := save v (Usize.wrapping_add 1#usize i) b r gv
      (by omega) (by omega) (hx _ cr)
    obtain ⟨_,_,p',q',g2,h2⟩ := save _ i (Usize.wrapping_add b 1#usize) s g1
      (by omega) (by omega) (hy _ cs)
    obtain ⟨_,_,p'',q'',g3,h3⟩ := save _ (Usize.wrapping_add 10#usize i)
      (Usize.wrapping_add b 1#usize) t g2 (by omega) (by omega) (hz _ ct)
    rw [c1] at h1
    rw [row] at h2
    rw [c2,row] at h3
    obtain ⟨small,eq⟩ := matchWord
    refine ⟨_,?_,g3,?_,?_,?_⟩
    · simp only [write_path_aux_24_loop.body,more i 10#usize hi,uncurry,bind_ok,lift,hr,hs,ht,
        p,q,p',q',p'',q'']
    · rw [h3.2 _ _ (by omega),h2.2 _ _ (by omega),h1.2 _ _ (by omega),bitAt]
    · intro j hj
      by_cases e : j = i.val
      · subst j
        refine ⟨r,?_,?_⟩
        · rw [h3.2 _ _ (by omega),h2.2 _ _ (by omega),h1.1]
        split at eq
        · rename_i zero
          subst y
          rw [zero,show 10*0+i.val = i.val by omega,h3.2 _ _ (by omega),h2.1,
            Result.ok_injective (hs.symm.trans hr)]
        subst z
        rw [show d.val = 1 by omega,show 10*1+i.val = 10+i.val by omega,h3.1,
          Result.ok_injective (ht.symm.trans hr)]
      obtain ⟨w,a1,a2⟩ := old j (by omega)
      have casesD : d.val = 0 ∨ d.val = 1 := by omega
      refine ⟨w,?_,?_⟩
      · rw [h3.2 _ _ (by omega),h2.2 _ _ (by omega),h1.2 _ _ (by omega),a1]
      rw [h3.2 _ _ (by omega),h2.2 _ _ (by omega),h1.2 _ _ (by omega),a2]
    intro c r hr
    rw [h3.2 _ _ (by omega),h2.2 _ _ (by omega),h1.2 _ _ (by omega),away c r hr]
  intro v
  simp only [write_path_aux_24_loop.body,ended,uncurry,bind_ok,id]

theorem pathAux (t : CTrace) (i : Usize) (d : U32) (x y z : Words)
    (g : Tracked sel t) (hi : i.val < 24) (hb : d.val < P24)
    (hx : Clean x.val) (hy : Clean y.val) (hz : Clean z.val)
    (order : Aligned d x y z) (next : U32) (which : next = if i.val = 0 then d else sel) :
    ∃ u, write_path_aux_24 t i d x y z = .ok u ∧ Tracked next u := by
  obtain ⟨b,eb,n⟩ := pathRow i hi
  obtain ⟨_,_,p,q,h,w⟩ := save t.state 0#usize b d g.1.1 (by decide) (by omega) hb
  obtain ⟨a,ea,f,route,same,frame⟩ := lanes _ x y z b d h hx hy hz (by omega) order w.1
  have away (c r : Nat) (off : r < b.val ∨ b.val+1 < r) : read a c r = read t.state c r :=
    (frame c r off).trans (w.2 _ _ (by omega))
  simp only [write_path_aux_24,eb,bind_ok,p,q,uncurry,ea]
  refine ⟨_,rfl,⟨f,g.1.2⟩,?_,?_,fun j l r => (away _ _ (by omega)).trans (g.2.pad j l r)⟩
  · rw [which]
    split
    · rw [← show b.val = 913 by omega,same]
    rw [away _ _ (by omega),g.2.first]
  intro j hj
  by_cases e : j = i.val
  · rw [e,← n]; exact route
  exact moveRoute (g.2.route _ hj) (fun c r l h => away c r (by omega))

#print axioms pathAux
end V2.ClientProof.Construction.Auxiliary
