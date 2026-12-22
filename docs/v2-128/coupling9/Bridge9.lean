import Frames
import Builder8
import Source7

noncomputable section
namespace V2.Coupling.R3.Bridge
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 ProverRefine5
open ZK3.Hybrid.Lazy ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
local notation "e₀" => Cost2.v2EquivF_comp

variable (x : Wire.PublicPayment) (D : IOP.Geometry M F G) (v : Builder.Valid x D)
local notation "A" => (Context7.pinned x)
local notation "u" => (Builder.input x D v)
local notation "p₀" => (Online.Input.bytes (Wire.statement A))
local notation "wit" => (R3.Witness.construct D e₀ A u (Builder.admissible x D v))
local notation "c₀" => (Online.request wit)

theorem payment : Payment A u := by
  refine ⟨Builder.valid x,?_,rfl,?_,rfl,R3.Witness.traceWF _⟩
  · intro b h
    obtain ⟨z,hz,eq,_⟩ := Builder.encoding x
    change (Builder.pub x).encode_public_bytes = _ at h
    rw [hz] at h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact eq
  · simp only [Builder.input,Builder.pub,Builder.variant,Context7.pinned,rustVariantOf]
    by_cases h : x.data.transfer = true <;> simp only [h,ite_true,ite_false,Bool.false_eq_true]

variable (H : MultiRho3.Hash) (s : Digest) (a : Tables)
local notation "b₀" => (bundle FieldOrder.layout e₀ H c₀ s)
local notation "L" => (MultiRho3.logOf e₀ H c₀ b₀)
set_option quotPrecheck false in
local notation "T" => (trial H (u).pub (u).trace s a.lo a.hi)
local notation "O" => (block ∘ H)

private theorem columns (p : Forest.Derivation.Public) (i : Fin 8)
    (fp : p.fingerprints = pinnedFingerprints)
    (ok : (MultiRho3.permSeed FieldOrder.layout e₀ p (H (List.ofFn p.bytes)) H s).ok i = true) :
    ∀ d ∈ [maskDDomain,h1PadDom,h2PadDom], ∀ j : Fin 1024,
      (colRowDraw O (columnSeed H p s i d) j).isSome := by
  have each (d : Slice U8) (c : Fin 3)
      (domain : bytes d.val = seedDomain ⟨2+c.val,by omega⟩) (j : Fin 1024) :
      (colRowDraw O (columnSeed H p s i d) j).isSome := by
    let r : Fin 3072 := ⟨c.val*1024+j.val,by omega⟩
    let k : Fin 5 := ⟨2+c.val,by omega⟩
    have ck : col r = k := by apply Fin.ext; dsimp [col,r,k]; omega
    have row : (⟨r.val%1024,by omega⟩ : Fin 1024) = j := Fin.ext (by dsimp [r]; omega)
    have hit := FieldOrder.allRows H p s i (FieldOrder.usableAt H p s i ok) r
    rw [FieldOrder.drawAt,ck,row] at hit
    rw [source H p s i fp k (by dsimp [k]; omega) d domain]
    exact hit
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact each _ 2 (by decide)
  · exact each _ 0 (by decide)
  · exact each _ 1 (by decide)

private theorem classifyR3 (lib : Prover11.Pinned11) (i : Fin 8)
    (y : Wire.PublicPayment) (inp : InputPair) (pay : Payment y inp) (t : IOP.Witness M)
    (goodDraw : (MultiRho3.permSeed FieldOrder.layout e₀ (Wire.statement y).bytes
      (H (List.ofFn (Wire.statement y).bytes.bytes)) H s).ok i = true)
    (r : Execution H (Wire.statement y).bytes s i inp a e₀ t) :
    Classified H (Wire.statement y).bytes s i (trial H inp.pub inp.trace s a.lo a.hi i) := by
  let P := (Wire.statement y).bytes
  have fp : P.fingerprints = pinnedFingerprints := pay.fp
  have ok : (MultiRho3.permSeed FieldOrder.layout e₀ P (H (List.ofFn P.bytes)) H s).ok i = true := goodDraw
  have nz (j : Fin 10) (h : MultiRho3.row H P (H (List.ofFn P.bytes)) s i j ≠ 0) :
      word H P s i j ≠ zeroBlk := by
    intro eq
    apply h
    rw [← roundtrip (MultiRho3.row H P (H (List.ofFn P.bytes)) s i j)]
    exact (congrArg value eq).trans (by decide +kernel)
  have both : word H P s i 1 ≠ zeroBlk ∧ word H P s i 3 ≠ zeroBlk := by
    simp only [MultiRho3.permSeed] at ok
    split at ok
    next h => exact ⟨nz 1 h.1,nz 3 h.2.2.1⟩
    next => contradiction
  obtain ⟨count,noise⟩ := FieldOrder.sequence H P s i ok
  have tag : salt H P s i 126#u8 = block (MultiRho3.tagWord H P (H (List.ofFn P.bytes)) s (i,0)) :=
    taggedSalt H P s i fp 0
  rw [← tag] at noise
  have val : FieldOrder.values H P s i = Coupling.values H P s i e₀ := by
    funext j
    simp only [FieldOrder.values,FieldOrder.cells,Coupling.values,Coupling.cells,expanded,
      MultiRho3.permSeed,MultiRho3.aligned,MultiRho3.traceOrder,Equiv.trans_apply,
      Equiv.apply_symm_apply,Equiv.prodCongr_apply,Prod.map]
  rw [val] at noise
  have cols := columns H s P i fp ok
  have trees := treeSalts H P s i fp
  obtain ⟨res,eq,ans⟩ :=
    OpenHash.V2.Prover9.Checked.prove_f5w24_attempt_refines_wire_of_valid (host H) (fast H)
      (pureDigest32 O) () O ⟨pureDigest32_spec _, fun _ => rfl⟩
      lib.less_eq lib.contains_eq lib.fresh_eq lib.wrapper_eq lib.box_eq lib.reserve_eq
      lib.truncate_eq lib.clear_eq lib.isErr_eq lib.sort_eq lib.dedup_eq lib.rev32_eq lib.rev8_eq
      inp.pub pay.valid y.data.toStatement t
      (fun j => Coupling.values H P s i e₀ (rustToModelOrder.symm j))
      pay.variant pay.index r.terminal r.term inp.trace pay.wf a.lo a.hi a.invLo a.invHi
      (block (MultiRho3.attemptSeed H s i)) (stmt H P) (word H P s i 1) (word H P s i 3)
      (word H P s i 2) (fun b h _ => Coupling.derived H P s i _ (pay.encoded b h))
      (contextBytes H P s i) rfl (word H P s i 4) (fun b h => binding H P s i fp _ (pay.encoded b h))
      (salt H P s i 125#u8) (word H P s i 7) (word H P s i 8) (word H P s i 9)
      rfl trees.1 trees.2.1 trees.2.2 both.1 both.2 r.mat r.pr r.built
      (List.ofFn (Coupling.values H P s i e₀)) count noise
      (cols _ (List.Mem.head _)) (cols _ (.tail _ (.head _)))
      (cols _ (.tail _ (.tail _ (.head _)))) (by simpa only [List.getElem?_ofFn,Fin.isLt,dite_eq_left,Fin.eta,Option.getD_some] using r.state) r.sum r.replay
  unfold Classified trial
  rw [eq]
  rcases ans with hr | ht | ⟨v',r',b,d,h,k,m,o,z,c,f,y,j,g,q,l,is,hit,layout⟩
  · exact .inl (congrArg _ hr)
  · exact .inr (.inl (congrArg _ ht))
  · exact .inr (.inr ⟨v',r',⟨b,d,h,k,m,o,z,c,f,y,j,g,q,l,is⟩,congrArg _ hit,layout⟩)

-- The first tape runs consecutively. The other two use the R3 permutations.
-- Do not assume usability of the old independently paired mask draws.
theorem bridge (lib : Prover11.Pinned11)
    (run : ∀ i, live e₀ b₀ L i → Nonempty
      (Execution H p₀ s i u a e₀ (Wire.Attempted.coeffWitness (wit).2.1.1)))
    (branches : ∀ i, live e₀ b₀ L i → Agreement H p₀ s i e₀ L (T i)) :
    AtLive e₀ b₀ L T := by
  apply liveOf H p₀ s
  intro i hl
  obtain ⟨r⟩ := run i hl
  exact ⟨classifyR3 H s a lib i A u (payment x D v) _ hl.1 r,branches i hl⟩

#print axioms payment
#print axioms bridge
end V2.Coupling.R3.Bridge
