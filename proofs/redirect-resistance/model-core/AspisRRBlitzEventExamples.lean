import AspisRRBlitzEventPartition

/-! Tiny actual interface executions. These are event/interface counterexamples,
not cryptographic attacks on Aspis. Honest statements are publicOf family, with
a fixed unit request chosen by the campaign. No fixed EMPTY fixture is used. -/
set_option autoImplicit false
namespace AspisRR.BlitzEvent.Examples
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealDelivered

def provider : Provider Bool Bool Unit Unit Bool Unit Unit Unit Unit Unit Bool Unit Unit where
  publicOf := fun f _ _ => f
  allowed := fun _ _ => True
  allowedDecidable := fun _ _ => inferInstance
  wellFormed := fun _ => True
  relation := fun _ _ => True
  relationDecidable := fun _ _ => inferInstance
  fixedFamily := fun _ _ => True
  witnessFor := fun _ _ _ => ()
  witnessFromFamily := fun _ _ _ _ => trivial
  allowedWellFormed := fun _ _ _ _ => trivial
  allowedWitness := fun _ _ _ _ => trivial
  witnessValid := fun _ _ => True
  allocationTotal := fun _ _ => True
  witnessValid_added := fun _ _ _ _ => trivial
  allocation_total_added := fun _ _ _ => trivial
  observeRead := fun _ _ _ => ()
  simObserveRead := fun _ _ _ => ()
  initial := ()
  simInitial := ()
  sampler := fun _ _ _ _ _ _ => .done ((), ())
  code := fun _ _ _ x _ _ _ _ => .done (some x, ())
  simulate := ⟨fun _ _ _ _ _ _ => .done ((), ()),
    fun _ _ _ x _ _ _ => .done (some x, ())⟩
  publicationStatement := id
  cost := fun _ => ⟨0, 0⟩
  charges := fun _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

def bottomProvider := { provider with code := fun _ _ _ _ _ _ _ _ => .done (none, ()) }
def parser : PublicParser Bool Bool Unit := ⟨some, fun _ => [()]⟩
def env : Environment Bool Unit Bool Unit Unit Unit Bool where
  verify := fun _ => .done true
  ownProve := fun _ _ _ coin => .done (some coin)
  contextStep := fun _ _ => ()
def draw (family coin : Bool) : Draw Bool Unit Unit Bool :=
  ⟨family, fun _ => (), fun _ => false, fun _ => false,
    fun _ => false, fun _ => false, fun _ => coin⟩
def ownCampaign : Campaign Bool Unit Unit Bool Unit Unit Unit :=
  .call () true fun _ => .prove true () fun _ => .submit (.done true) fun _ => .stop true
def ownLog := (execution provider env .real () ownCampaign (draw false true)).2

theorem own_visible : visible ownLog =
    [.called (), .reply (some false), .proved true (some true), .verdict true true] := rfl

theorem own_contract : RedirectContract provider parser ownLog := by
  refine ⟨3, true, true, rfl, rfl, ?_, false, ?_, (), ?_, ?_⟩
  · change true ∉ [false]; simp
  · change false ∈ [false]; simp
  · change () ∈ [()]; simp
  · change () ∈ [()]; simp

theorem own_not_delivered : ¬ RedirectDelivered provider parser (visible ownLog) := by
  rw [own_visible]
  rintro ⟨k, pub, s, hk, hs, _, ho, _⟩
  have hkp : k = 3 ∧ pub = true := by
    rcases k with _ | _ | _ | _ | k <;> simp at hk
    exact ⟨rfl, hk⟩
  obtain ⟨rfl, rfl⟩ := hkp
  have hst : s = true := Option.some.inj hs.symm
  subst s
  exact ho (by change true ∈ [true]; simp)

theorem own_not_withheld : ¬ RedirectWithheldOnly provider parser ownLog := by
  rintro ⟨k, pub, s, _, hn⟩
  apply hn
  refine ⟨0, false, false, some false, ?_, ?_, rfl, (), ?_, ?_⟩
  · change Entry.event (.checked 0 false true) ∈
      [Entry.event (.request 0 () false), .event (.checked 0 false true),
       .event (.samplerStarts 0), .event (.codeStarts 0), .event (.replyReturned 0 (some false) true),
       .event (.ownReply true (some true)), .event (.submitted 0 true true)]
    simp
  · change Entry.event (.replyReturned 0 (some false) true) ∈
      [Entry.event (.request 0 () false), .event (.checked 0 false true),
       .event (.samplerStarts 0), .event (.codeStarts 0), .event (.replyReturned 0 (some false) true),
       .event (.ownReply true (some true)), .event (.submitted 0 true true)]
    simp
  · change () ∈ [()]; simp
  · change () ∈ [()]; simp

def bottomCampaign : Campaign Bool Unit Unit Bool Unit Unit Unit :=
  .call () true fun _ => .submit (.done true) fun _ => .stop true
def bottomLog := (execution bottomProvider env .real () bottomCampaign (draw false true)).2

theorem bottom_contract : RedirectContract bottomProvider parser bottomLog := by
  refine ⟨2, true, true, rfl, rfl, ?_, false, ?_, (), ?_, ?_⟩
  · change true ∉ [false]; simp
  · change false ∈ [false]; simp
  · change () ∈ [()]; simp
  · change () ∈ [()]; simp

theorem bottom_not_delivered : ¬ RedirectDelivered bottomProvider parser (visible bottomLog) := by
  rintro ⟨_, _, _, _, _, _, _, u, hu, _⟩
  exact List.not_mem_nil (show u ∈ [] from hu)

theorem bottom_not_withheld : ¬ RedirectWithheldOnly bottomProvider parser bottomLog := by
  rintro ⟨k, pub, s, _, hn⟩
  apply hn
  refine ⟨0, false, false, none, ?_, ?_, rfl, (), ?_, ?_⟩
  · change Entry.event (.checked 0 false true) ∈
      [Entry.event (.request 0 () false), .event (.checked 0 false true),
       .event (.samplerStarts 0), .event (.codeStarts 0), .event (.replyReturned 0 none true),
       .event (.submitted 0 true true)]
    simp
  · change Entry.event (.replyReturned 0 none true) ∈
      [Entry.event (.request 0 () false), .event (.checked 0 false true),
       .event (.samplerStarts 0), .event (.codeStarts 0), .event (.replyReturned 0 none true),
       .event (.submitted 0 true true)]
    simp
  · change () ∈ [()]; simp
  · change () ∈ [()]; simp

/-- Disproves the requested two-piece implication even for an actual real
execution with perfectly aligned successful publications. -/
theorem two_piece_partition_false :
    ¬ (RedirectContract provider parser ownLog →
      RedirectDelivered provider parser (visible ownLog) ∨ RedirectWithheldOnly provider parser ownLog) := by
  intro h
  exact (h own_contract).elim own_not_delivered own_not_withheld

/-- A no-delivery campaign can learn the family from correlated OWN coins.
Thus no-delivery alone does not imply the public-only theft law's disclosure. -/
def leakCampaign : Campaign Bool Unit Unit Bool Unit Unit Unit :=
  .call () false fun _ => .prove false () fun rep => .stop (rep.getD false)

theorem no_delivery_can_reveal_family (b : Bool) :
    NoDelivery (execution bottomProvider env .real () leakCampaign (draw b b)).2 ∧
    (execution bottomProvider env .real () leakCampaign (draw b b)).1.1 = b := by
  constructor
  · intro i rep
    change Entry.event (.replyReturned i rep true) ∉
      [Entry.event (.request 0 () b), .event (.checked 0 b true),
       .event (.samplerStarts 0), .event (.codeStarts 0), .event (.replyReturned 0 none false),
       .event (.ownReply false (some b))]
    simp
  · rfl

theorem own_aligned : DeliveredAligned provider parser ownLog := by
  intro u hu
  exact hu

theorem bottom_two_piece_false :
    ¬ (RedirectContract bottomProvider parser bottomLog →
      RedirectDelivered bottomProvider parser (visible bottomLog) ∨
        RedirectWithheldOnly bottomProvider parser bottomLog) := by
  intro h
  exact (h bottom_contract).elim bottom_not_delivered bottom_not_withheld

#check own_visible
#print axioms own_visible
#check own_aligned
#print axioms own_aligned
#check bottom_two_piece_false
#print axioms bottom_two_piece_false
#check own_contract
#check own_not_delivered
#check own_not_withheld
#check bottom_contract
#check bottom_not_delivered
#check bottom_not_withheld
#check two_piece_partition_false
#check no_delivery_can_reveal_family
#print axioms own_contract
#print axioms own_not_delivered
#print axioms own_not_withheld
#print axioms bottom_contract
#print axioms bottom_not_delivered
#print axioms bottom_not_withheld
#print axioms two_piece_partition_false
#print axioms no_delivery_can_reveal_family
end AspisRR.BlitzEvent.Examples
