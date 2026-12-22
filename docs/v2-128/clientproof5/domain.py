"""Generate one induction per translated encoder loop and one simulation per range."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
previous = out.parent.parent / "proof4/src"

encoding = """import DomainShape
noncomputable section
namespace V2.ClientProof.Domain
open Aeneas Aeneas.Std AspisV2Client f5w24_prover aspis_core.field
open V2.ClientProof.Interval (inc number more ended returned)
open V2.ClientProof.Matrix (Range)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open V2.ClientProof.Interval (Channels Pack)
open speed_kernels.m31_simd
set_option pp.maxSteps 300
"""
for phase, width in [(1, 8), (2, 3)]:
    outer = f"encode_c{phase}_block_into_loop0"
    for kind in range(1, phase + 1):
        inner = f"{outer}_loop{kind}"
        encoding += f"""
theorem leaf{phase}{kind} (d e : BlockDomainF5) (ch : Channels) (off n : Usize)
    (b : Slice U8) (k : Nat) (i : Usize) (len : i.val+k = n.val) (a : Slice U8)
    (h : {inner} ⟨i,n⟩ d a ch off = .ok (e,b)) : e = d := by
  induction k generalizing i a with
  | zero =>
    have eq := UScalar.val_eq_imp i n (by omega)
    subst i
    unfold {inner} at h
    rw [loop.eq_1] at h
    simp only [{inner}.body,ended,uncurry,bind_ok,Result.ok.injEq,Prod.mk.injEq] at h
    exact h.1.symm
  | succ k ih =>
    have lt : i.val < n.val := by omega
    have next := number i n lt
    unfold {inner} at h
    rw [loop.eq_1] at h
    simp only [{inner}.body.eq_def d ch off ⟨i,n⟩ a,more i n lt,uncurry,bind_ok,lift,Std.bind_assoc] at h
    have left : (inc i).val + k = n.val := by omega
    specialize ih (inc i) left
    iterate 24
      obtain ⟨_,_,h⟩ := returned h
    exact ih _ h
"""
    encoding += f"""
theorem encode{phase} (d e : BlockDomainF5) (job : Pack {width}#usize) (n top : Usize)
    (b : Slice U8) (c' : Channels) (s' : Slice M31x4)
    (k : Nat) (i : Usize) (len : i.val+k = top.val)
    (a : Slice U8) (c : Channels) (s : Slice M31x4)
    (h : {outer} ⟨i,top⟩ d job a c s n = .ok (e,b,c',s')) : e = d := by
  induction k generalizing i a c s with
  | zero =>
    have eq := UScalar.val_eq_imp i top (by omega)
    subst i
    unfold {outer} at h
    rw [loop.eq_1] at h
    simp only [{outer}.body,ended,uncurry,bind_ok,Result.ok.injEq,Prod.mk.injEq] at h
    exact h.1.symm
  | succ k ih =>
    have lt : i.val < top.val := by omega
    have next := number i top lt
    unfold {outer} at h
    rw [loop.eq_1] at h
    simp only [{outer}.body.eq_def job n ⟨i,top⟩ d a c s,more i top lt,uncurry,bind_ok,lift,Std.bind_assoc] at h
    obtain ⟨⟨c1,s1⟩,_,h⟩ := returned h
"""
    if phase == 2:
        encoding += "    split at h <;> simp only [Std.bind_assoc,bind_ok,uncurry] at h\n"
    for kind in range(1, phase + 1):
        encoding += f"""    · obtain ⟨⟨d1,a1⟩,run,h⟩ := returned h
      have eq := leaf{phase}{kind} d d1 _ _ n a1 n.val 0#usize (Nat.zero_add _) a run
      subst d1
      exact ih (inc i) (by omega) a1 c1 s1 h
"""
    encoding += f"\n#print axioms encode{phase}\n"

(out / "DomainEncoding.lean").write_text(encoding + "end V2.ClientProof.Domain\n")

buffers = (previous / "ClientBuffers.lean").read_text()
steps = (previous / "ClientCommitments.lean").read_text()
header = buffers[:buffers.index("theorem c1Buffers")].replace("import ClientCommitments", "import DomainEncoding")
ranges = header + """
theorem remember {S T : Type} {R : S → S → Prop} {x : Result T} {f g : T → Result S}
    (h : ∀ a, x = .ok a → Sim R (f a) (g a)) : Sim R (Std.bind x f) (Std.bind x g) := by
  intro a ha
  obtain ⟨b,hb,hf⟩ := returned ha
  rw [hb,bind_ok]
  exact h b hb _ hf

def domainPair (x y : Block) := Domain.Shape x.1 ∧ Domain.Shape y.1 ∧ x.2 = y.2

"""
for p, width in [(1, 8), (2, 3)]:
    start = steps.index(f"theorem c{p}Reset")
    ranges += steps[start:steps.index("  rintro j", start)].replace("Reset", "Pair").replace(
        "resetBlock", "domainPair").replace("(x y : Block)", "(size : v.val.length = 1024) (x y : Block)")
    ranges += f"""  rintro j ⟨d,u,c,s,l,r,o⟩ ⟨d',tail⟩ ⟨hd,hd',eq⟩
  change (u,c,s,l,r,o) = tail at eq
  subst tail
  change Domain.Shape d at hd
  change Domain.Shape d' at hd'
  simp only [c{p}Step,lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut,encode_c{p}_block_into,
    ite_true,Std.bind_assoc,hd.len,hd'.len,Domain.reset d d' ⟨n,v⟩ _ hd hd' size]
  apply remember
  intro d1 fill
  have good := Domain.stable _ _ _ _ hd' size fill
  apply remember
  rintro ⟨d2,u1,c1,s1⟩ enc
  have eq := Domain.encode{p} d1 d2 job _ _ u1 c1 s1 {width} 0#usize rfl _ _ _ enc
  subst d2
  apply same
  intro hashes
  apply same
  rintro ⟨roots,out⟩
  exact pureSim ⟨good,good,rfl⟩

"""
    start = buffers.index(f"theorem c{p}Buffers")
    text = buffers[start:buffers.index(f"#print axioms c{p}Buffers", start)]
    text = text[:text.index("    (shared")] + """    (hd : Domain.Shape ws.dom) (hd' : Domain.Shape ws'.dom)
    (size : ws.shared1024.lo_pts.val.length = 1024)
    (diff : ws' = {ws with dom := ws'.dom})
""" + text[text.index("    (run"):]
    text = text.replace("Buffers", "Domain").replace("∃ last'", "Domain.Shape last.dom ∧ ∃ last'")
    text = text.replace("  unfold", """  generalize eq : ws'.dom = dom' at diff hd'
  subst ws'
  let ws' := {ws with dom := dom'}
  unfold""", 1)
    text = text.replace("hz',_,_,_,_,_,_,eq", "hz',good,_,eq").replace("Reset", "Pair")
    text = text.replace("initial other ⟨dom,leaves,ch,scratch,size,sub,rfl⟩","size initial other ⟨hd,hd',rfl⟩")
    text = text.replace("    change o = o' at eq", """    have eq := congrArg (fun z => z.2.2.2.2.2) eq
    change o = o' at eq""")
    text = text.replace("refine ⟨{ ws'", "refine ⟨good,{ ws'").replace("← shared,", "ws',")
    ranges += text + f"#print axioms c{p}Domain\n\n"

(out / "DomainRanges.lean").write_text(ranges + "end V2.ClientProof.Interval\n")

folded = (previous.parent.parent / "proof3/src/ClientFolded.lean").read_text()
fold = header.replace("import DomainEncoding", "import DomainRanges") + """
def foldPair (x y : WorkerScratch24 × Output) :=
  Domain.Shape x.1.dom ∧ Domain.Shape y.1.dom ∧ x.1.shared1024.lo_pts.val.length = 1024 ∧
    y.1 = {x.1 with dom := y.1.dom} ∧ x.2 = y.2

theorem domainStep (seed : Seed) (job : Packed) (active i : Usize)
    (x y : WorkerScratch24 × Output) (rel : foldPair x y) :
    Sim foldPair (foldedStep seed job active i x) (foldedStep seed job active i y) := by
  obtain ⟨a,out⟩ := x
  obtain ⟨b,out'⟩ := y
  obtain ⟨hd,hd',size,e,r⟩ := rel
  change out = out' at r
  subst out'
  change Domain.Shape a.dom at hd
  change Domain.Shape b.dom at hd'
  change a.shared1024.lo_pts.val.length = 1024 at size
  change b = {a with dom := b.dom} at e
  generalize eq : b.dom = dom' at e hd'
  subst b
  by_cases yes : i < active
  · simp only [foldedStep,yes,ite_true,lift,uncurry,bind_ok,alloc.vec.Vec.deref_mut,
      Std.bind_assoc,hash_folded_active_g_batch,Domain.reset a.dom dom' a.shared1024 _ hd hd' size]
    apply remember
    intro d fill
    have good := Domain.stable _ _ _ _ hd' size fill
    iterate 11
      apply same
      intro
    apply same
    rintro ⟨root,sub⟩
    apply same
    intro bytes
    exact pureSim ⟨good,good,size,rfl,rfl⟩
  simp only [foldedStep,yes,ite_false,lift,uncurry,bind_ok,alloc.vec.Vec.deref_mut,Std.bind_assoc]
  apply same
  intro hashes
  apply same
  rintro ⟨root,sub⟩
  apply same
  intro bytes
  exact pureSim ⟨hd,hd',size,rfl,rfl⟩

"""
fold += folded[folded.index("theorem foldedBuffers"):].replace("foldedBuffers","foldedDomain").replace(
    "(input : SameInputs ws ws')", """(hd : Domain.Shape ws.dom) (hd' : Domain.Shape ws'.dom)
    (size : ws.shared1024.lo_pts.val.length = 1024)
    (diff : ws' = {ws with dom := ws'.dom})""").replace(
    "∃ last'", "Domain.Shape last.dom ∧ ∃ last'").replace("hz',_,eq", "hz',good,_,_,_,eq").replace(
    " aligned", " foldPair").replace("stepAligned", "domainStep").replace(
    "⟨input,rfl⟩", "⟨hd,hd',size,diff,rfl⟩").replace("refine ⟨last'", "refine ⟨good,last'")
(out / "DomainFold.lean").write_text(fold)

bound = (out / "WriterBound15.lean").read_text()
bound = "import DomainJobs\nimport WriterBound15\n" + bound[bound.index("noncomputable section"):]
bound = bound[:bound.index("  exact submittedComparison")].replace(
    "writerComparison","domainComparison").replace("Workspace.tasks","Workspace.bufferJobs")
bound += """  exact writerComparison e keys D pay args ok fields families links client extra lo hi other io mode w
    plans cb new published after
    (fun x z j s i => Workspace.scheduled _ _ new _ _ _ (jobs x z j s i)) suffix large small budget

#print axioms domainComparison
end V2.Coupling.Fifteen
"""
(out / "DomainBound15.lean").write_text(bound)
