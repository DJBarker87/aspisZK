import AspisRRBlitzB2aW2Frontier

/-! Connect public-byte binding to the actual delivered-newness predicate.
No fixed EMPTY statement is used; the campaign chooses the honest statements. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW2
open HonestCall HonestCall.Rev2 AspisRR.BlitzB2a
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
  AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealKSBridge AspisRR.RealReuse AspisRR.RealReuseKS
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.OraclePortStoredExperimentC4
variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}

/-- One parser's structural refinement. Owner: system statement codec. -/
def ParserByBytes (V : PublicParser Pub Statement Nullifier) : Prop :=
  ∀ x y : Pub, x.pubBytes = y.pubBytes → V.parse x = V.parse y

/-- One provider's exposed transcript grammar, indexed by its publication's
own statement. Owner: privacy/provider. Does not assume exclusion or bounds. -/
def ExposedFrames
    (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (cls : Classification Bytes) : Prop :=
  ∀ pub q, q ∈ RPL.exposed pub → cls .transcript q → TranscriptFrame pub.statement q

/-- A NEW parsed statement cannot contact a shown initial frame. This closes
the direct-initial branch under the two explicit structural owner obligations. -/
theorem new_initial_not_shown
    (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Pub Statement Nullifier) (D : Decoder) (cls : Classification Bytes)
    (hstmt : RPL.base.publicationStatement = Input.statement)
    (parser : ParserByBytes V) (frames : ExposedFrames RPL cls)
    (J : List (Entry Pub Request Input Bytes State Ctx ⊕ Aux Bytes State))
    (c : Coins) (pos j : Nat) (pub : Input)
    (failure : FailAtC RPL V RelS (extF D c) J pos j pub) (root : State) :
    ¬ ∃ k, ShownBy RPL J k (AspisRR.Fixed.semanticStartAddress pub.statement root) ∧
      cls .transcript (AspisRR.Fixed.semanticStartAddress pub.statement root) := by
  rintro ⟨k,⟨shown,delivered,exposed⟩,kind⟩
  have eq := initial_contact_binds pub.statement shown.statement root (frames shown _ exposed kind)
  obtain ⟨_,s,hs,fresh,_⟩ := failure
  apply fresh
  rw [deliveredBook_visible]
  apply List.mem_filterMap.mpr
  refine ⟨RPL.base.publicationStatement shown,?_,?_⟩
  · exact List.mem_filterMap.mpr ⟨.event (.replyReturned k (some shown) true),delivered,rfl⟩
  · rw [hstmt] at hs ⊢
    rw [← parser pub.statement shown.statement eq]
    exact hs

/-- The remaining installed-row object: an actual row read whose address is
patched but not in the shown transcript set. With classification this includes
hidden transcript points and any cross-class contact; neither is discarded. -/
def UncoveredRow (D : Decoder) (H : Bytes → State) (ps : List (Bytes × State × Nat))
    (i : Input) (points : Bytes → Prop) : Prop :=
  ∃ a u, (a,u) ∈ rowsLog D (effective ps H) i ∧ findPatch ps a ≠ none ∧ ¬ points a

theorem new_frontier_uncovered
    (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Pub Statement Nullifier) (D : Decoder) (cls : Classification Bytes)
    (hstmt : RPL.base.publicationStatement = Input.statement)
    (parser : ParserByBytes V) (frames : ExposedFrames RPL cls)
    (J : List (Entry Pub Request Input Bytes State Ctx ⊕ Aux Bytes State))
    (c : Coins) (pos j : Nat) (pub : Input) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (q : Bytes)
    (failure : FailAtC RPL V RelS (extF D c) J pos j pub)
    (point : ∃ k, ShownBy RPL J k q ∧ cls .transcript q)
    (frontier : Frontier D H ps pub (fun a => ∃ k, ShownBy RPL J k a ∧ cls .transcript a) q) :
    q ∉ (rowsLog D (effective ps H) pub).map Prod.fst ∨
      UncoveredRow D H ps pub (fun a => ∃ k, ShownBy RPL J k a ∧ cls .transcript a) := by
  rcases frontier with terminal | ⟨root,eq⟩ | ⟨a,u,ha,hp,⟨root,eq⟩ | hn⟩
  · exact Or.inl terminal
  · exact (new_initial_not_shown RPL V D cls hstmt parser frames J c pos j pub failure root (eq ▸ point)).elim
  · refine Or.inr ⟨a,u,ha,hp,?_⟩
    intro h
    exact new_initial_not_shown RPL V D cls hstmt parser frames J c pos j pub failure root (eq ▸ h)
  · exact Or.inr ⟨a,u,ha,hp,hn⟩

end AspisRR.BlitzB2aW2
#check AspisRR.BlitzB2aW2.new_initial_not_shown
#print axioms AspisRR.BlitzB2aW2.new_initial_not_shown
#check AspisRR.BlitzB2aW2.new_frontier_uncovered
#print axioms AspisRR.BlitzB2aW2.new_frontier_uncovered
