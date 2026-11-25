import CausalOneTxNodes12c
import CausalCompletenessInterface12c

/- Authored one-transaction byte specification, not a Rust refinement. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open PVSim.Prelude
open AspisR1.OraclePortCompactDraft (Parsed rowShape le32)
attribute [local instance] Classical.propDecidable

/-- Total fixed-width field encoder. Well-formedness below requires the input
width, so neither truncation nor added zeros affects any well-formed field. -/
def field12c (n : Nat) (b : Bytes) : Bytes := (b ++ List.replicate n 0).take n
@[simp] theorem field_length12c (n : Nat) (b : Bytes) :
    (field12c n b).length = n := by
  simp only [field12c,List.length_take,List.length_append,List.length_replicate]
  omega

theorem field_exact12c (n : Nat) (b : Bytes) (h : b.length = n) : field12c n b = b := by
  simp [field12c,List.take_append,h]

/-- Low sixteen bytes of each zero-high 32-byte value. -/
def compactWide12c (b : Bytes) : Bytes :=
  (List.range (b.length / 32)).flatMap fun i => (b.drop (32*i)).take 16

def semanticPayload12c (p : Publication) (r : Nat) : Bytes :=
  (semanticPayload10 ⟨p,[]⟩ r).2

def semanticStored12c (p : Publication) (r : Nat) : Bytes :=
  let size := (rowShape r).2
  field12c (if 14 ≤ r then size/2 else size)
    (if 14 ≤ r then compactWide12c (semanticPayload12c p r) else semanticPayload12c p r)

def semanticFrame12c (p : Publication) (r : Nat) : Bytes :=
  [⟨(rowShape r).1 % 256, Nat.mod_lt _ (by decide)⟩] ++
  le32 (rowShape r).2 ++ semanticStored12c p r

def semanticBytes12c (p : Publication) : Bytes :=
  (List.range 27).flatMap (semanticFrame12c p)

/-- Each 832-byte opening in query order: C1, C2, salts1/2, folded, salt3. -/
def openingBytes12c (q : QueryOpening8) : Bytes :=
  field12c 480 q.c1.leaf.payload ++ field12c 128 q.c2.leaf.payload ++
  bytes q.c1.leaf.salt ++ bytes q.c2.leaf.salt ++
  field12c 128 q.folded.leaf.payload ++ bytes q.folded.leaf.salt

def slotBytes12c (slots : MergedSlots13p) (t cap : Nat) : Bytes :=
  field12c (32*cap) ((slots[t]?.getD []).flatMap bytes)

def certificateBytes12c (cert : Certificate13p) : Bytes :=
  field12c 384 (cert.val.flatMap claimsPayload13p)

/-- Fixed one-transaction offsets: root16; semantic48; y17031;
inactive7495; round07527; folded-root/round17751; final8007;
openings10055; merged slots28359/37831/47303; certificate55431.
Errors have no encoding. Only packed13p is a successful result.
The public statement is an explicit argument; no additional private data. -/
def encodeSummed12c (_x : Public) (p : Publication) : PackResult13p → Bytes
  | .error13p _ => []
  | .packed13p cert slots =>
    [65,83,80,73,83,0,0,2,2,0,0,0,0,0,0,0] ++ bytes p.roots.1 ++
    field12c 6983 (semanticBytes12c p) ++
    field12c 464 (compactWide12c (payload13p p 27)) ++
    field12c 32 (payload13p p 28) ++ field12c 224 (payload13p p 29) ++
    field12c 256 (payload13p p 30) ++ field12c 2048 (payload13p p 31) ++
    field12c (22*832) (p.openings.flatMap openingBytes12c) ++
    slotBytes12c slots 0 296 ++ slotBytes12c slots 1 296 ++ slotBytes12c slots 2 254 ++
    certificateBytes12c cert

theorem encodeSummed_length12c (x : Public) (p : Publication)
    (cert : Certificate13p) (slots : MergedSlots13p) :
    (encodeSummed12c x p (.packed13p cert slots)).length = 55815 := by
  have hb : (bytes p.roots.1).length = 32 := by simp [bytes]
  simp only [encodeSummed12c,slotBytes12c,certificateBytes12c,
    List.length_append,field_length12c,hb,List.length_cons,List.length_nil]

/-- Explicit public field conditions, not a parser/acceptance hypothesis.
shape13p includes all record and opening widths, query range and folded q/4.
canonicalPublication13p enforces the M31 and zero-high value conditions.
No claim here that every actual honest call meets these conditions. -/
def WellFormedPublication12c (p : Publication) : Prop :=
  shape13p p = true ∧ canonicalPublication13p p = true ∧
  (semanticBytes12c p).length = 6983

/-- A successful post-processor result must contain precisely its selected slots;
this predicate does not require verifier acceptance or a parser result. -/
def SuccessfulPack12c (p : Publication) (r : PackResult13p) : Prop :=
  ∃ cert slots, r = .packed13p cert slots ∧ mergedSlots13p p = .ok slots

/-- Parsed fields as functions of the publication and successful pack result.
The semantic records retain framing; the parser expands compact values. -/
def parsedFields12c (x : Public) (p : Publication) (r : PackResult13p) : Parsed :=
  ⟨encodeSummed12c x p r,(List.range 27).map fun row =>
    [⟨(rowShape row).1 % 256, Nat.mod_lt _ (by decide)⟩] ++
      le32 (rowShape row).2 ++ semanticPayload12c p row⟩

/-- STATED obligation, no axiom/theorem asserting it. The remaining proof must
establish scan from canonicalPublication13p at its four fixed regions and
22 openings; semanticRows at 48/6983 from the 27 framed records, using the
zero-high compact/expand inverse. Slot/certificate bytes are outside both.
Header admission and length are separate focused lemmas. -/
def RoundTrip12c : Prop := ∀ (x : Public) (p : Publication) (r : PackResult13p),
  WellFormedPublication12c p → slotFits12c p → SuccessfulPack12c p r →
  AspisOneTx.parseSummed (encodeSummed12c x p r) = some (parsedFields12c x p r)

inductive PublishedBytesResult12c where
  | invalidPublic12c
  | retryExhausted12c
  | privateCheckFailed12c (why : PrivateFailure7)
  | environment12c (why : Environment7)
  | packFailure12c (why : PackError13p)
  | published12c (attempt : Nat) (publication : Publication) (body : Bytes)

/-- Composite honest-call body, before the further verifier self-check.
i.stored in OutputProperties (AspisHonestCompletenessStatement:66) is parsed
directly by parseSummed and is therefore the 55815-byte BODY. Candidate
account framing is outside this stored carrier and is not prepended here. -/
def honestPublishedBytes12c {C D : Type} (s : CallInputs7 C D) (a : ArithFinal13p)
    (store : Store) : Program Bytes State PublishedBytesResult12c :=
  bind (honestCallGuarded s store) fun call =>
  match call.outcome with
  | .invalidPublic => .done .invalidPublic12c
  | .exhausted => .done .retryExhausted12c
  | .privateCheckFailed why => .done (.privateCheckFailed12c why)
  | .environment why => .done (.environment12c why)
  | .published k pub => bind (packPost13p a s.publicInput pub) fun packed =>
    match packed with
    | .error13p why => .done (.packFailure12c why)
    | .packed13p cert slots => .done (.published12c k pub
        (encodeSummed12c s.publicInput pub (.packed13p cert slots)))

#print axioms field_exact12c
#print axioms encodeSummed_length12c
end PVSim.Causal
end
