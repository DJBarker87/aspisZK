import d1route.Snapshot

noncomputable section
namespace V2Model.D1Route.Family
open FG V2.Redirect2
open Redirect3 (Note targets view Game)
open D1Inst.Chain (original returned remaining)
open V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The deposit occupies lane three, pair zero as in the separate ledger.
Allow the recipient to belong to this account for some key draws. -/
def received : Note 1 := ⟨.output original.path 0 true,0,.transferRecipient 0⟩

def inventory (x : Keys 1) (a : SpendEntry) :=
  if a.wit.recipientOwner = owner (x 0) then [remaining,received] else [remaining]

structure Links (x : Keys 1) (d : DepositNote) (a b : SpendEntry) : Prop where
  lane : d.lane = 3
  position : d.pairIdx = 0
  deposited : d.owner = owner (x 0)
  transfer : a.pub.kind = .privateTransfer
  withdrawal : b.pub.kind = .withdrawal
  keyA : a.wit.sk = x 0
  keyB : b.wit.sk = x 0
  saltA : a.wit.salt = d.salt
  saltB : b.wit.salt = a.wit.changeSalt
  ownerA : a.wit.changeOwner = owner (x 0)
  ownerB : b.wit.changeOwner = owner (x 0)

theorem registered {x : Keys 1} {d : DepositNote} {a b : SpendEntry}
    (h : Links x d a b) (ok : LedgerValid (profile d1) ⟨[d],[a,b]⟩) :
    Registered x ⟨[d],[a,b]⟩ ([returned,original] ++ inventory x a) := by
  have dep : d.salt = original.path.salt d1 x := by
    have e : d.salt = v2FaerieSaltSpec.depositSalt d.lane d.pairIdx :=
      (ok.depositsValid 0 (by simp)).2.2
    rw [e,h.lane,h.position]
    rfl
  have first : ProfileSpendRelation (profile d1) a.pub a.wit := ok.spendsValid 0 (by simp)
  have second : ProfileSpendRelation (profile d1) b.pub b.wit := ok.spendsValid 1 (by simp)
  have ch : a.wit.changeSalt = returned.path.salt d1 x := by
    rw [first.2.1,h.keyA,h.saltA,dep]
    rfl
  have final : b.wit.changeSalt = remaining.path.salt d1 x := by
    rw [second.2.1,h.keyB,h.saltB,ch]
    rfl
  have recSalt : a.wit.recipientSalt = received.path.salt d1 x := by
    rw [first.2.2 h.transfer,h.keyA,h.saltA,dep]
    rfl
  have pos : NoteOrigin.deposit 0 d.lane d.pairIdx = original.origin := by
    rw [h.lane,h.position]
    rfl
  have extra : received ∈ inventory x a ↔ a.wit.recipientOwner = owner (x 0) := by
    have ne : received ≠ remaining := fun eq => by
      have := congrArg Note.origin eq
      contradiction
    unfold inventory
    split <;> simp [ne] <;> assumption
  have terminal : remaining ∈ inventory x a := by unfold inventory; split <;> simp
  have members (q : Note 1) : q ∈ [returned,original] ++ inventory x a →
      q = returned ∨ q = original ∨ q = remaining ∨
        (q = received ∧ a.wit.recipientOwner = owner (x 0)) := by
    unfold inventory
    split <;> simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] <;> tauto
  constructor
  · intro q hq
    unfold Note.backed
    simp only [notes,createdNotes,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,
      List.flatMap_cons,List.flatMap_nil,h.transfer,h.withdrawal,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false]
    rcases members q hq with rfl|rfl|rfl|⟨rfl,own⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),rfl,ch,h.ownerA⟩
    · exact ⟨_,Or.inl rfl,pos,dep,h.deposited⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),rfl,final,h.ownerB⟩
    · exact ⟨_,Or.inr (Or.inl rfl),rfl,recSalt,own⟩
  · intro c hc j own
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [notes,createdNotes,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,
      List.flatMap_cons,List.flatMap_nil,h.transfer,h.withdrawal,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl
    · exact ⟨original,by simp,pos.symm,rfl,dep.symm⟩
    · exact ⟨received,List.mem_append_right _ (extra.mpr own),rfl,rfl,recSalt.symm⟩
    · exact ⟨returned,by simp,rfl,rfl,ch.symm⟩
    · exact ⟨remaining,List.mem_append_right _ terminal,rfl,rfl,final.symm⟩

/-- For this two-spend shape it suffices to identify the two entries and
the recorded requests. The registry follows for every successful tape. -/
theorem registry {V : Type} {r k : ℕ} (g : Game d1 (Fin 2) V 1 2 r k)
    (W : Wallet g) (p : Redirect3.Pin.Pool g)
    (shape : ∀ z, (recovery g W).ok z.1 z.2 →
      let v := view g (recovery g W) z
      ∃ d a b, ledger g W p z = ⟨[d],[a,b]⟩ ∧ Links z.1 d a b ∧
        v.2 = [1,0] ∧ g.spend z.1 0 = original ∧ g.spend z.1 1 = returned ∧
        g.inventory z.1 v = inventory z.1 a) : Registry g W p := by
  intro z ok
  obtain ⟨d,a,b,eq,h,qs,s,t,inv⟩ := shape z ok
  have valid := ledgerValid g W p z ok
  rw [eq] at valid
  rw [eq,targets,qs,inv,List.map_cons,List.map_cons,List.map_nil,s,t]
  exact registered h valid

open D1Inst.Chain (keys deposit transfer withdrawal pkEq recipient dig pk)
theorem concrete : Links keys deposit D1Inst.Chain.transfer withdrawal ∧ inventory keys D1Inst.Chain.transfer = [remaining] := by
  refine ⟨⟨rfl,rfl,pkEq.symm,rfl,rfl,rfl,rfl,rfl,rfl,pkEq.symm,pkEq.symm⟩,?_⟩
  apply ite_eq_right
  intro same
  have diff : dig recipient 0 ≠ dig pk 0 := by decide
  exact diff (congrFun (same.trans pkEq) 0)

#print axioms registered
#print axioms registry
#print axioms concrete
end V2Model.D1Route.Family
