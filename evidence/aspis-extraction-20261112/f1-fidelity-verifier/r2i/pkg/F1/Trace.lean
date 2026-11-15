/-
F1 (fidelity run, stage S3, test only). The intermediate values of the one-transaction verifier, computed by the
emitted definitions in the order of the emitted `one_tx.verify_hooked` (Funs.lean) and of the emitted
`one_tx.final_sumcheck_checks`, at the program's digest instance `SolanaDigest`. Each emitted function is called
on the values the previous emitted calls returned; each value is printed as `<step>\t<value>`. The Rust test
`rust/f1_trace.rs` (appended under cfg(test) to one_tx.rs of this lane's tree copy only) calls the same Rust
functions in the same order and prints the same lines. Values: WideExact (E) as the hex of the emitted
`WideExact.to_le_bytes`; QM31 (K) as its four M31 limbs `c0.a,c0.b,c1.a,c1.b`; byte strings as hex.
Never imported by a proof.
-/
module
public import Aeneas
public import AspisX1.Funs
public import F1.Print
@[expose] public section
open Aeneas Aeneas.Std Result AspisX1

namespace F1.Trace

abbrev E := aspis_core.field.wide_exact.WideExact
abbrev K := aspis_core.field.QM31

def eHex (x : E) : Result String := do
  let b ← aspis_core.field.wide_exact.WideExact.to_le_bytes x
  ok (F1.Pr.hex (F1.bytesOfArray b))

def kStr (x : K) : String := s!"{x.c0.a.val},{x.c0.b.val},{x.c1.a.val},{x.c1.b.val}"

def eList (xs : List E) : Result String := do
  let acc ← xs.mapM eHex
  ok (String.intercalate " " acc)

/-- The trace runs in `IO` (the Aeneas `do` elaborator for `Result` takes no `let mut`); an emitted call's
    `Result` is lifted: its value, or an IO error naming the Aeneas failure. -/
instance : MonadLift Result IO where
  monadLift r := match r.match with
    | .ok a => pure a
    | .div => throw (IO.userError "div")
    | .vis (.fail e) _ => throw (IO.userError s!"fail:{F1.Pr.aeneasError e}")

def kList (xs : List K) : String := String.intercalate " " (xs.map kStr)
def nList (xs : List Nat) : String := String.intercalate "," (xs.map toString)
def sHex (s : Slice Std.U8) : String := F1.Pr.hex (F1.bytesOfSlice s)

def variant : aspis_r1_cost_probe.transport.Variant → String
  | .S1 => "S1" | .S2 => "S2" | .D => "D"

def err (r : core.result.Result Unit aspis_r1_cost_probe.verifier.Error) : String :=
  F1.Pr.rustResult r (fun _ => "()") F1.Pr.verifierError

def errOf {T : Type} (r : core.result.Result T aspis_r1_cost_probe.verifier.Error) : String :=
  match r with
  | .Ok _ => "Ok"
  | .Err e => s!"Err({F1.Pr.verifierError e})"

/-- The lines; on the first `Err` of a step the trace ends with that step's error, as the verifier would. -/
def lines (stmt : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (proof : Slice Std.U8) :
    IO (List String) := do
  let D := SolanaDigest.Insts.Aspis_coreDigestDigest32
  let hook := aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
  let mut out : List String := []
  let r0 ← aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape proof
  out := out ++ [s!"parse\t{err r0}"]
  if let .Err _ := r0 then return out
  let r1 ← aspis_r1_cost_probe.verifier.candidate.canonical_scan proof
  out := out ++ [s!"canonical\t{err r1}"]
  if let .Err _ := r1 then return out
  let g := Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO
  let (r2, g1) ← aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed D stmt proof () hook g
  let .Ok p := r2 | return out ++ [s!"prepare\t{errOf r2}"]
  out := out ++ [s!"prepared.variant\t{variant p.variant}",
    s!"prepared.roots\t{String.intercalate " " (p.roots.val.map (fun a => F1.Pr.hex (F1.bytesOfArray a)))}",
    s!"prepared.gamma\t{← eHex p.gamma}", s!"prepared.kappa\t{← eHex p.kappa}",
    s!"prepared.alpha\t{← eList p.alpha.val}", s!"prepared.rho\t{kStr p.rho}",
    s!"prepared.queries\t{nList (p.queries.val.map (·.val))}",
    s!"prepared.semantic_alpha\t{kList p.semantic_alpha.val}",
    s!"prepared.z\t{String.intercalate " " (p.z.val.map (fun pt => kStr pt.x ++ ";" ++ kStr pt.y))}",
    s!"prepared.claim\t{← eHex p.claim}", s!"prepared.state\t{F1.Pr.hex (F1.bytesOfArray p.state)}",
    s!"g\t{← eList g1.val}"]
  let r3 ← aspis_r1_cost_probe.verifier.QueryGeometry.for_range p.queries 0#usize aspis_r1_cost_probe.compact.QUERIES
  let .Ok geo := r3 | return out ++ [s!"geometry\t{errOf r3}"]
  out := out ++ [s!"geometry.start\t{geo.start.val}",
    s!"geometry.inverses\t{String.intercalate " " (geo.inverses.val.map (fun a => nList (a.val.map (·.val))))}",
    s!"geometry.line_z\t{nList (geo.line_z.val.map (·.val))}"]
  let i ← aspis_r1_cost_probe.compact.OFF_OPENINGS
  let i1 ← aspis_r1_cost_probe.compact.OFF_NODES
  let openings ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
    { start := i, «end» := i1 }
  let r4 ← aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums openings p.queries p.rho p.alpha g1 geo hook
  let .Ok sums := r4 | return out ++ [s!"fold_sums\t{errOf r4}"]
  out := out ++ [s!"fold_sums.lhs1\t{← eHex sums.lhs1}", s!"fold_sums.rhs1\t{← eHex sums.rhs1}",
    s!"fold_sums.rhs2\t{← eHex sums.rhs2}"]
  let r5 ← aspis_r1_cost_probe.verifier.candidate.one_tx.relation_view proof
  let .Ok v := r5 | return out ++ [s!"relation_view\t{errOf r5}"]
  out := out ++ [s!"view.round0\t{sHex v.round0}", s!"view.round1\t{sHex v.round1}",
    s!"view.final_message\t{sHex v.final_message}"]
  let a0 ← Array.index_usize p.alpha 0#usize
  let r6 ← aspis_r1_cost_probe.verifier.finish_relation_round v.round0 a0 p.claim 0#usize
  let .Ok c1 := r6 | return out ++ [s!"relation.round0\t{errOf r6}"]
  out := out ++ [s!"relation.round0\t{← eHex c1}"]
  let a1 ← Array.index_usize p.alpha 1#usize
  let r7 ← aspis_r1_cost_probe.verifier.finish_relation_round v.round1 a1 c1 1#usize
  let .Ok claim := r7 | return out ++ [s!"relation.round1\t{errOf r7}"]
  out := out ++ [s!"relation.round1\t{← eHex claim}"]
  -- final_sumcheck_checks, step by step
  let ic ← aspis_r1_cost_probe.verifier.candidate.one_tx.format.OFF_CERTIFICATE
  let cert ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) proof { start := ic }
  let t ← aspis_r1_cost_probe.transcript.Transcript.resume D () p.state
  let cb ← aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes claim sums.rhs2
  let (lambda, t1) ← (aspis_r1_cost_probe.transcript.Transcript.scalar_k D t
    aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_CLAIMS (Array.to_slice cb) : Result _)
  out := out ++ [s!"final.claims_bytes\t{F1.Pr.hex (F1.bytesOfArray cb)}", s!"final.lambda\t{kStr lambda}"]
  let we ← aspis_core.field.wide_exact.WideExact.mul_qm31 sums.rhs2 lambda
  let start ← aspis_core.field.wide_exact.WideExact.add claim we
  out := out ++ [s!"final.start\t{← eHex start}"]
  let (rr, _) ← aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds D t1 cert start
  let .Ok (current, r) := rr | return out ++ [s!"final.rounds\t{errOf rr}"]
  out := out ++ [s!"final.current\t{← eHex current}", s!"final.r\t{kList r.val}"]
  let (eq, digits) ← aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables r
  out := out ++ [s!"final.eq\t{kList eq.val}", s!"final.digits\t{String.intercalate " | " (digits.val.map (fun a => kList a.val))}"]
  let r8 ← aspis_r1_cost_probe.verifier.candidate.one_tx.final_message_at v.final_message eq
  let .Ok fAt := r8 | return out ++ [s!"final.f_at\t{errOf r8}"]
  out := out ++ [s!"final.f_at\t{← eHex fAt}"]
  let r9 ← aspis_r1_cost_probe.weights.Weights.new p.variant p.semantic_alpha p.z
  let .Ok w := r9 | return out ++ [s!"final.weights\t{errOf r9}"]
  let s1 ← core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.wide_exact.WideExact)) p.alpha { «end» := 2#usize }
  let r10 ← aspis_r1_cost_probe.weights.Weights.mle_at w s1 p.kappa eq digits
  let .Ok wAt := r10 | return out ++ [s!"final.w_at\t{errOf r10}"]
  out := out ++ [s!"final.w_at\t{← eHex wAt}"]
  let r11 ← aspis_r1_cost_probe.verifier.candidate.one_tx.query_weight_mle_pairs p geo r
  let .Ok qAt := r11 | return out ++ [s!"final.q_at\t{errOf r11}"]
  let q ← aspis_core.field.QM31.mul qAt lambda
  let we2 ← aspis_core.field.wide_exact.WideExact.from_qm31 q
  let combined ← aspis_core.field.wide_exact.WideExact.add wAt we2
  let lhs ← aspis_core.field.wide_exact.WideExact.mul fAt combined
  let b ← core.cmp.PartialEq.ne.trait_default aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact lhs current
  out := out ++ [s!"final.q_at\t{kStr qAt}", s!"final.combined\t{← eHex combined}", s!"final.f_at_combined\t{← eHex lhs}",
    s!"final.check\t{if b then "Err(Relation)" else "Ok(())"}"]
  if b then return out
  -- the emitted final_sumcheck_checks itself, for its verdict on the same inputs
  let rf ← aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks D p v.final_message claim sums.rhs2 geo cert () hook
  out := out ++ [s!"final_sumcheck_checks\t{err rf}"]
  -- Merkle: the merged keys and the three merged trees
  let k0 ← aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys p.queries false
  let k1 ← aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys p.queries true
  out := out ++ [s!"merkle.keys\t{nList (k0.val.map (·.val))}", s!"merkle.keys_folded\t{nList (k1.val.map (·.val))}"]
  let i3 ← aspis_r1_cost_probe.compact.OFF_FOLDED_ROOT
  let i4 ← aspis_r1_cost_probe.compact.OFF_ROUND1
  let fr ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof { start := i3, «end» := i4 }
  let folded : Array Std.U8 32#usize := F1.array32OfBytes (F1.bytesOfSlice fr)
  let root0 ← Array.index_usize p.roots 0#usize
  let root1 ← Array.index_usize p.roots 1#usize
  let m0 ← aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree D proof k0 root0 0#usize ()
  let m1 ← aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree D proof k0 root1 1#usize ()
  let m2 ← aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree D proof k1 folded 2#usize ()
  out := out ++ [s!"merkle.folded_root\t{F1.Pr.hex (F1.bytesOfArray folded)}", s!"merkle.tree0\t{err m0}",
    s!"merkle.tree1\t{err m1}", s!"merkle.tree2\t{err m2}"]
  let rv ← aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved D stmt proof ()
  out := out ++ [s!"verify_unobserved\t{err rv}"]
  return out

end F1.Trace
