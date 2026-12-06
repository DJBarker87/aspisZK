import CausalStreams

/- Causal prefix code. The full comparison with runAttempt is not asserted in
this file. In particular finite salt storage needs a bounded-use transport. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge

/-- Every redundant binding read is retained; the following salt address uses
that iteration's received binding value. Recursion is on symbolic length. -/
def saltsCode (c : Context) (seed : State) (tag : Fin 256) :
    List Nat → Program Bytes State (List State × Trace)
  | [] => .done ([],[])
  | i :: rest => askAll [(bindingFrame c).address] fun av =>
      let f := ExtraFrame.salt (answerAt av 0) c.nonce tag i seed
      askAll [f.address] fun sv => bind (saltsCode c seed tag rest) fun r =>
        .done (answerAt sv 0 :: r.1,bindingFrame c :: f :: r.2)

def materialCode (enc : Encoder480) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) : Program Bytes State Prelude.Result :=
  let mf := maskFrame c s.root
  askAll [mf.address] fun mv => bind (streamCode false (answerAt mv 0) 21375 initial) fun m =>
    match m.value with
    | none => .done ⟨.Rejected .maskExhausted,store,mf :: m.trace⟩
    | some ms =>
      let sf := Prelude.sourceFrame c s.root
      let af := bindingFrame c
      askAll [sf.address,af.address] fun sv =>
        let df := ExtraFrame.dSeed (answerAt sv 1) (answerAt sv 0)
        askAll [df.address] fun dv => bind (streamCode true (answerAt dv 0) 4096 initial) fun d =>
          let before := mf :: m.trace ++ [sf,af,df] ++ d.trace
          match d.value with
          | none => .done ⟨.Rejected .dExhausted,store,before⟩
          | some ds =>
            bind (saltsCode c s.saltSeed 0x71 (List.range (2^18))) fun c1 =>
            bind (saltsCode c s.saltSeed 0xf1 (List.range (2^18))) fun c2 =>
            .done ⟨.Accepted ⟨eraseEncoder enc w ⟨ms⟩ ds,answerAt c1.1,answerAt c2.1,ms,ds⟩,
              store,before ++ c1.2 ++ c2.2⟩

def preludeCode (st : Statement) (w : Witness) (coins : Coins) (enc : Encoder480)
    (available : Fin 16 → Bool) (store : Store) : Program Bytes State Prelude.Result :=
  match getSecrets coins available with
  | .error os => .done ⟨.Rejected (if os then .entropyOS else .entropyZero),store,[]⟩
  | .ok s =>
    let pf := ExtraFrame.statement st.pub.pubBytes
    askAll [pf.address] fun pv =>
      let bf := ExtraFrame.precommit st.pub.pubBytes st.variant (answerAt pv 0) s.nonce
      askAll [bf.address] fun bv =>
        let ctx : Context := ⟨answerAt pv 0,answerAt bv 0,s.nonce⟩
        match reserve (answerAt pv 0) s.nonce store with
        | none => .done ⟨.Rejected .reservation,store,[pf,bf]⟩
        | some ns => bind (materialCode enc w ctx s ns) fun r =>
            .done {r with trace := [pf,bf] ++ r.trace}

/-- Tree events are assembled from received labels. The future root is a
terminal receipt annotation and is not consulted when forming any query. -/
def levelsCode (x : Public) (d : PModel.Input) (height : Nat) :
    Nat → Nat → PModel.Row → (State → List SEvent) → Program Bytes State SRun
  | _,0,row,events =>
      let root := row 0
      askAll [frameAddress x (.start root)] fun vs =>
        .done ⟨[],events root ++
          [.treeBuilt (PModel.id d) .C1 height (PModel.offset height height) root,
           .ordinary (.query (.start root) (answerAt vs 0) false true (root,[]))],none⟩
  | level,n+1,row,events =>
      let indices := List.range (PModel.width height (level+1))
      askAll (indices.map fun i => frameAddress x (.node (row (2*i)) (row (2*i+1)))) fun vs =>
        let newer := answerAt vs
        let nodes := indices.map fun i => SEvent.buildNode (PModel.id d) .C1 level i
          (PModel.offset height level + 2*i) (PModel.offset height level + 2*i+1)
          (row (2*i)) (row (2*i+1)) (newer i) false false (row (2*i),[])
        levelsCode x d height (level+1) n newer (fun root => events root ++ nodes)

def treeCode (x : Public) (d : PModel.Input) (height : Nat) : Program Bytes State SRun :=
  let indices := List.range (PModel.width height 0)
  askAll (indices.map fun i => frameAddress x (.leaf 0x71 (d.payload i) (d.salt i))) fun vs =>
    let row := answerAt vs
    let leaves := fun root => indices.map fun i =>
      SEvent.commit .C1 ⟨PModel.id d,root,i,0x71,d.payload i,d.salt i,row i⟩
        (row i) false false (root,[])
    levelsCode x d height 0 height row leaves

structure AttemptData where
  variant : Fin 256
  witness : Witness
  coins : Coins
  encoder : Encoder480
  available : Fin 16 → Bool
  store : Store

/-- Finite base-256 encoding of the per-call nonce, rather than a free attempt
counter. Singleton ownership requires no injectivity lemma for this encoding. -/
def nonceId (nonce : State) : Nat :=
  (bytes nonce).foldr (fun b n => b.val + 256*n) 0

/-- Recorded answers provide the raw ExtraFrame values required by toCall.
The fallback is data for unqueried addresses, never an oracle/history access. -/
def received (rs : List (Bytes × State)) : Hash := fun a =>
  ((rs.reverse.find? (fun q => q.1 = a)).map Prod.snd).getD zero

/-- Generic Seed maps to the model's per-attempt data. History is only copied
into the returned table by toCall; every oracle read goes through askAll.
No equality with the direct-style joined model is claimed yet. -/
def honestCode {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) : Program Bytes State (JointCall SRun) :=
  let d := data seed
  bind (record (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)) fun r =>
    let p := r.2
    match p.outcome with
    | .Rejected _ => .done (toCall x h (received r.1) p.trace.length
        ⟨d.coins,p.store,p.trace.map EEvent.read,p.outcome⟩)
    | .Accepted ready => bind (treeCode x (input (nonceId d.coins.1) ready) 18) fun tree =>
        .done (toCall x h (received r.1) p.trace.length
          ⟨d.coins,p.store,p.trace.map EEvent.read ++ tree.events.map
            (fun e => .structured (relocate p.trace.length e)),p.outcome⟩)

/-- Exact causal comparison on the entropy-error branch, with arbitrary H'.
This is deliberately named by its restriction, not causal_eval. -/
theorem honestCode_entropy_eval {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (os : Bool)
    (failed : getSecrets (data seed).coins (data seed).available = .error os) :
    eval H (honestCode data seed x h) =
      let p := prelude ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
        (eraseEncoder (data seed).encoder) (data seed).available (data seed).store
      (joinedReads x H (join x H (nonceId (data seed).coins.1) (data seed).coins p 18),
       toCall x h H p.trace.length (join x H (nonceId (data seed).coins.1) (data seed).coins p 18)) := by
  simp [honestCode,preludeCode,prelude,failed,record,AspisV8R19.OracleProgramOps.bind,eval,join,toCall,
    joinedReads,projected,afterReads]

#print axioms honestCode_entropy_eval
end PVSim.Causal
end
