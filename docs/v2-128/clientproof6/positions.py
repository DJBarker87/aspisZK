"""Carry the physical locations through all three permutation writer loops."""
from pathlib import Path
out = Path("proof6/src")
base = Path("proof/src")
rows = (base/"WriteRows.lean").read_text()
block = (base/"WriteBlock.lean").read_text()
head = (out/"Position.lean").read_text().split("def peek")[0].replace("import RoundStores","import Position")
text = head
for name, end, length, prop, step in [
    ("row","theorem allRows",24,
     "Writes t.state S.state (base.val+r.val) K (stateWords rows r.val) ∧ S.aux = t.aux",
     """    refine ⟨?_,same⟩
    dsimp only
    rw [next]
    apply nextCell acc hs.1 hv (plus (by omega)) (by rw [plus (by omega)]; omega)
    simp only [stateWords,found ha,Option.getD_some,found hx]"""),
    ("allRows","theorem auxRows",12,
     "Many t.state S.state base.val K 24 (stateWords rows) ∧ S.aux = t.aux",
     """    refine ⟨?_,fixed.trans same⟩
    dsimp only
    rw [next]
    exact nextRow acc wrote"""),
    ("auxRows","#print",4,
     "Many t.aux S.aux (base.val+2) K 3 (auxWords rows) ∧ S.state = t.state",
     """    refine ⟨?_,same⟩
    dsimp only
    rw [next]
    apply nextRow acc
    have pos : j.val = base.val+2+q.val := by
      have eq : (Usize.wrapping_add base 2#usize).val = base.val+2 :=
        plus (by change base.val+2 ≤ 1024; omega)
      unfold j
      rw [plus (by omega),eq]
    have x0 := beginRow s.aux (base.val+2+q.val) (auxWords rows q.val)
    have x1 := nextCell (x := x) x0 hs.2 hv pos lt
      (by simp only [auxWords,triple,found ha,Option.getD_some,found hx])
    have x2 := nextCell (x := y) x1 h hw pos lt
      (by simp only [auxWords,triple,found ha,Option.getD_some,found hy])
    exact nextCell x2 h' hu pos lt
      (by simp only [auxWords,triple,found ha,Option.getD_some,found hz])""")]:
    s = rows[rows.index("theorem "+name):rows.index(end)]
    s = s.replace("theorem "+name,"theorem place"+name.title())
    s = s.replace("Good u :=", "Good u ∧\n      "+prop.replace("S.","u.").replace(" K ",f" {length} ")+" :=")
    s = s.replace(f"p.2.val+n = {length}", f"p.2.val+n = {length} ∧\n    "+
                  prop.replace("S.","p.1.").replace(" K "," p.2.val "))
    begin = "beginRow _ _ _" if length == 24 else "beginRows _ _ _ _"
    s = s.replace("⟨ht,rfl⟩","⟨ht,rfl,"+begin+",rfl⟩").replace("⟨hs,e⟩","⟨hs,e,acc,same⟩")
    s = s.replace("⟨u,hu,h⟩ := row","⟨u,hu,h,wrote,fixed⟩ := placeRow")
    s = s.replace(",?_⟩\n    ·",",by dsimp only; omega,?_⟩\n    ·")
    s = s.replace("    dsimp only; omega\n  rintro",step+"\n  rintro")
    s = s.replace("  exact ⟨s,by",f"  dsimp only at acc\n  rw [show i.val = {length} by omega] at acc\n  exact ⟨s,by")
    text += s.replace("],hs⟩", "],hs,acc,same⟩")
(out/"PhysicalRows.lean").write_text(text+"end V2.ClientProof.Round\n")

s = block[block.index("theorem addRate"):block.index("theorem block")]
s = s.replace("theorem addRate","theorem placeRate").replace(" 0 14 := by",""" 0 14 ∧
      Writes t.state z.1.state (base.val+12) 14 rate.val ∧ z.1.aux = t.aux := by""")
s = s.replace(" 0 p.2.2.val\n",""" 0 p.2.2.val ∧
    Writes t.state p.1.state (base.val+12) p.2.2.val rate.val ∧ p.1.aux = t.aux
""").replace("by funext j; simp [absorb]⟩","(by funext j; simp [absorb]),beginRow _ _ _,rfl⟩")
s = s.replace("⟨e,g,c,eq⟩","⟨e,g,c,eq,acc,same⟩").replace("cv,?_⟩","cv,?_,?_,same⟩")
i = s.index("    dsimp only\n    rw [ev")
j = s.index("  rintro ⟨u,v,i⟩",i)
s = s[:i]+"    ·\n"+"".join("  "+l for l in s[i:j].splitlines(True))+"""    dsimp only
    rw [next]
    have pos : (Usize.wrapping_add base 12#usize).val = base.val+12 :=
      plus (by change base.val+12 ≤ 1024; omega)
    exact nextCell acc g.1 hw pos (by omega) (List.getElem?_eq_getElem li)
"""+s[j:]
s = s.replace("at e eq","at e eq acc").replace("at eq\n  exact","at eq acc\n  exact").replace("],g,c,eq⟩","],g,c,eq,acc,same⟩")
text = head.replace("import Position","import PhysicalRows") + s
text += """
structure Stored (t : CTrace) (base : Nat) (s : State24) (rate : Rate) (z : State24) : Prop where
  rows : ∃ r a, History s rate 11 r a z ∧
    (∀ j < 12, ∀ c < 24, peek t.state c (base+j) = (stateWords r j)[c]?) ∧
    (∀ j < 4, ∀ c < 3, peek t.aux c (base+2+j) = (auxWords a j)[c]?)
  input : ∀ c < 14, peek t.state c (base+12) = rate.val[c]?

def Away (t u : CTrace) (base : Nat) :=
  (∀ c j, j < base ∨ base+13 ≤ j →
    peek u.state c j = peek t.state c j ∧ peek u.aux c j = peek t.aux c j) ∧
  (∀ c, 14 ≤ c → peek u.state c (base+12) = peek t.state c (base+12))

"""
s = block[block.index("theorem block"):block.index("#print")]
s = s.replace("theorem block","theorem physical").replace(
    "state24OfArray v = Perm.permute24 (absorb (state24OfArray s) rate.val 0 14)","""Stored u (16*k.val) (state24OfArray s) rate (state24OfArray v) ∧ Away t u (16*k.val)""")
s = s.replace("  have fits", """  have pos : 16*k.val = base.val := by
    have sz : 1024 < UScalar.size .Usize := UScalar.hSize 1024#usize
    unfold base
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [pos]
  have fits""")
s = s.replace("c1,e1⟩ := addRate","c1,e1,input,aux0⟩ := placeRate")
s = s.replace("  obtain ⟨z,rows", """  have start : value r' 0 = state24OfArray s := (rowSet h0 (by decide)).1
  obtain ⟨z,rows""").replace("quad v r' a g0 ha","storedRounds v r' a g0 ha rate (by rw [start]; exact e1)\n  rw [start] at e2")
s = s.replace("h3,g3⟩ := allRows","h3,g3,states,aux1⟩ := placeAllrows").replace("h4,g4⟩ := auxRows","h4,g4,extra,fixed⟩ := placeAuxrows")
s = s.replace("by dsimp only at e1; rw [e2,e1]⟩","""?_,?_⟩
  case refine_2 =>
    refine ⟨⟨rows,aux,e2,?_,extra.1⟩,?_⟩
    · rw [fixed]; exact states.1
    intro c hc
    rw [fixed,states.2 _ _ (by omega)]
    exact input.1 _ hc
  case refine_3 =>
    refine ⟨?_,?_⟩
    · intro c j limit
      rw [fixed,states.2 _ _ (by omega),extra.2 _ _ (by omega),aux1]
      exact ⟨input.2.2 _ _ (by omega),by rw [show u.aux = t.aux from aux0]⟩
    intro c hc
    rw [fixed,states.2 _ _ (by omega)]
    exact input.2.1 c hc""")
(out/"PhysicalBlock.lean").write_text(text+s+"#print axioms physical\nend V2.ClientProof.Round\n")
