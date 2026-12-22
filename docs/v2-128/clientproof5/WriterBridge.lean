import WriterEquations
noncomputable section
namespace V2.ClientProof.Construction.Auxiliary
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open ZK3.Campaign.Seeded.Online Coupling.R3 Value
open scoped V2.Sound.Concrete Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local irreducible] actual made matrix Pin3.lanes Pin3.edge Pin3.edges Pin3.enabled

def Blocks (s : Statement) (D : Geometry M F G) (t : CTrace) :=
  ∀ i : Row, ∀ j : Fin 31, (number i).val < 912 → pending s (number i).val j.val →
    Pin3.lanes s (matrix D t) i j = 0

theorem families (a : Args) (h : ValidInput a) (p : Wire.PublicPayment)
    (fields : Request.fields a = Request.inputs p) (D : Geometry M F G)
    (blocks : Blocks p.data.toStatement D (made a h)) :
    Families p.data.toStatement D (made a h) := by
  intro i j pend
  by_cases low : (number i).val < 912
  · exact blocks _ _ low pend
  let r := (number i).val
  change ¬r < 912 at low
  change pending _ r _ at pend
  unfold pending at pend
  have ge : ¬r/16 < 57 := by omega
  have high : ¬j.val < 7 := by intro lt; rw [ite_eq_left lt] at pend; exact ge pend.1
  rw [ite_eq_right high,ite_eq_right ge] at pend
  unfold Pin3.lanes
  dsimp only
  rw [ite_eq_right high]
  unfold pack
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_right
  unfold Pin3.payment paymentD1
  rw [show (number i).val = r from rfl]
  split at pend
  · have j1 : 24 ≤ 4*(j.val-7)+k.val := by omega
    rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    obtain ⟨_,_,w,_⟩ := schedule a h
    have eq : r = 913 + 4*((r-913)/4) := by omega
    have route := w.1.2 ((r-913)/4) (by omega)
    rw [← eq] at route
    exact pathEquation D _ _ (by omega) route _
  obtain ⟨src,range⟩ := pend
  rcases range with range|⟨q,m,wd⟩
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left src]
    exact amountAt a h D r src _
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  split
  · unfold digests; dsimp only; split_ifs <;> first | omega | rfl
  unfold scalar
  split
  · exact ite_eq_right (by omega)
  rw [ite_eq_right (by omega),ite_eq_left ⟨wd,m⟩,m,withdrawalAt a h D p fields wd,sub_self]

def BlockLinks (s : Statement) (t : CTrace) :=
  ∀ i : Link3, (i.val < 11 ∨ i.val = 15 ∨ 16 < i.val) → Pin3.enabled s i = true →
    let e := Pin3.edge i
    ∀ k < e.src.width, actual t (Fin.ofNat 27 (e.src.start+k)) (Fin.ofNat 1024 e.src.r) =
      actual t (Fin.ofNat 27 (e.dst.start+k)) (Fin.ofNat 1024 e.dst.r)

theorem stored (t : CTrace) (c r : Nat) (hc : c < 24) (hr : r < 1024)
    (x : U32) (h : read t.state c r = some x) :
    actual t (Fin.ofNat 27 c) (Fin.ofNat 1024 r) = (x.val : M) := by
  have lt : c < t.state.val.length := by rw [t.state.property]; exact hc
  simp only [read,List.getElem?_eq_getElem lt,Option.bind_some] at h
  unfold actual words clientColumn
  simp only [Fin.ofNat, Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt (by omega : c < 27),
    dite_eq_left hc,List.getElem?_map,h,Option.map_some,Option.getD_some]

def valueLink (n : Nat) : Edge :=
  ⟨0,0,⟨base n,0,10,1⟩,⟨1014+n/2,n%2,if n = 0 then 0 else 1,1⟩⟩

theorem valueEdges (n : Nat) (lt : n < 3) :
    Pin3.edge (Fin.ofNat 138 (11+n)) = valueLink n := by
  unfold Pin3.edge Pin3.edges valueLink base
  interval_cases n <;> rfl

theorem copiedAmounts (a : Args) (h : ValidInput a) (n : Nat) (lt : n < 3) :
    let e := valueLink n
    ∀ k < e.src.width, actual (made a h) (Fin.ofNat 27 (e.src.start+k)) (Fin.ofNat 1024 e.src.r) =
      actual (made a h) (Fin.ofNat 27 (e.dst.start+k)) (Fin.ofNat 1024 e.dst.r) := by
  obtain ⟨z,_,w,⟨inVal,outVal,_,_,change⟩,_⟩ := schedule a h
  have p := w.2 n lt
  rw [ite_eq_left lt] at p
  have len : n < (amounts a z).val.length := by rw [Array.property]; exact lt
  let x := (amounts a z).val[n]
  have src := (p x (List.getElem?_eq_getElem len)).2.1
  have dst : read (made a h).state (if n = 0 then 0 else 1) (1014+n/2) = some x := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl
    · exact inVal
    · exact outVal
    exact change
  dsimp only [valueLink]
  intro k hk
  rw [show k = 0 by omega,Nat.add_zero,Nat.add_zero,
    stored _ _ _ (by decide) (by unfold base; omega) _ src,
    stored _ _ _ (by split <;> decide) (by omega) _ dst]

theorem links (s : Statement) (a : Args) (h : ValidInput a)
    (blocks : BlockLinks s (made a h)) : OtherCopies s (made a h) := by
  intro i skip enabled
  by_cases rem : i.val < 11 ∨ i.val = 15 ∨ 16 < i.val
  · exact blocks _ rem enabled
  by_cases slotEdge : i.val = 16
  · have eq : i = 16 := Fin.ext slotEdge
    subst i
    have edge : Pin3.edge 16 = ⟨0,0,⟨913,0,0,1⟩,⟨1017,1,1,1⟩⟩ := by
      unfold Pin3.edge Pin3.edges; rfl
    rw [edge]
    dsimp only
    intro k hk
    obtain ⟨_,_,w,_⟩ := schedule a h
    have flag := (built a h).2.2.2.selected
    have eq : slot (witnessInput a) = (if (witnessInput a).selected_second then 1#u32 else 0#u32) := by
      unfold slot; cases (witnessInput a).selected_second <;> rfl
    rw [show k = 0 by omega,stored _ _ _ (by decide) (by decide) _ w.1.1,
      stored _ _ _ (by decide) (by decide) _ flag,eq]
  let n := i.val-11
  have lt : n < 3 := by unfold n; omega
  have eq : i = Fin.ofNat 138 (11+n) := by
    apply Fin.ext
    change i.val = (11+n)%138
    unfold n; omega
  rw [eq,valueEdges n lt]
  exact copiedAmounts a h n lt

#print axioms families
#print axioms copiedAmounts
#print axioms links
end V2.ClientProof.Construction.Auxiliary
