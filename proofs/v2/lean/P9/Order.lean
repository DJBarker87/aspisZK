import P9.Node

noncomputable section
namespace V2.ZK.Honest.Trial.Domain
open V2.Sound V2.Sound.RO
open scoped Classical V2.Sound.Concrete

attribute [local irreducible] power

theorem squareStep {n : ℕ} {a b : Point}
    (prev : power (2^n) = a) (cell : mul a a = b) : power (2^(n+1)) = b := by
  rw [pow_succ,mul_two,powerAdd,prev,cell]

theorem half : power (2^30) = (-1,0) := by
  have h0 : power (2^0) = g := by
    rw [pow_zero,show (1:ℕ) = Nat.succ 0 from rfl,power.eq_2,power.eq_1]
    simp [mul]
  have h1 : power (2^1) = (7,777079998) := squareStep h0 (by decide)
  have h2 : power (2^2) = (97,141701737) := squareStep h1 (by decide)
  have h3 : power (2^3) = (18817,1720333214) := squareStep h2 (by decide)
  have h4 : power (2^4) = (708158977,683185920) := squareStep h3 (by decide)
  have h5 : power (2^5) = (334835419,1444967316) := squareStep h4 (by decide)
  have h6 : power (2^6) = (2042371533,1362265296) := squareStep h5 (by decide)
  have h7 : power (2^7) = (212706801,1223819887) := squareStep h6 (by decide)
  have h8 : power (2^8) = (421007138,256177860) := squareStep h7 (by decide)
  have h9 : power (2^9) = (6346213,905523693) := squareStep h8 (by decide)
  have h10 : power (2^10) = (1022251061,788094511) := squareStep h9 (by decide)
  have h11 : power (2^11) = (1633461177,574296567) := squareStep h10 (by decide)
  have h12 : power (2^12) = (595037635,2111542451) := squareStep h11 (by decide)
  have h13 : power (2^13) = (1799120754,343598868) := squareStep h12 (by decide)
  have h14 : power (2^14) = (438833264,1327019128) := squareStep h13 (by decide)
  have h15 : power (2^15) = (1389168750,838891026) := squareStep h14 (by decide)
  have h16 : power (2^16) = (1543902459,1632329423) := squareStep h15 (by decide)
  have h17 : power (2^17) = (1330239767,1446369578) := squareStep h16 (by decide)
  have h18 : power (2^18) = (1420207432,2023238517) := squareStep h17 (by decide)
  have h19 : power (2^19) = (2015554631,1088093947) := squareStep h18 (by decide)
  have h20 : power (2^20) = (996212859,1140996376) := squareStep h19 (by decide)
  have h21 : power (2^21) = (1434706457,1835793811) := squareStep h20 (by decide)
  have h22 : power (2^22) = (13610297,1064696601) := squareStep h21 (by decide)
  have h23 : power (2^23) = (785043271,1260750973) := squareStep h22 (by decide)
  have h24 : power (2^24) = (838195206,1774253895) := squareStep h23 (by decide)
  have h25 : power (2^25) = (579625837,1690787918) := squareStep h24 (by decide)
  have h26 : power (2^26) = (1179735656,1241207368) := squareStep h25 (by decide)
  have h27 : power (2^27) = (590768354,978592373) := squareStep h26 (by decide)
  have h28 : power (2^28) = (32768,2147450879) := squareStep h27 (by decide)
  have h29 : power (2^29) = (0,2147483646) := squareStep h28 (by decide)
  have h30 : power (2^30) = (2147483646,0) := squareStep h29 (by decide)
  exact h30.trans (by decide)

theorem full : power (2^31) = (1,0) := squareStep half (by decide)

theorem repeatUnit (k n : ℕ) (h : power k = (1,0)) : power (k*n) = (1,0) := by
  induction n with
  | zero => rw [mul_zero]; exact power.eq_1
  | succ n ih => rw [mul_add,mul_one,powerAdd,ih,h]; decide

theorem period (k : ℕ) (h : power k = (1,0)) : 2^31 ∣ k := by
  suffices s : ∀ i : ℕ, i ≤ 31 → 2^i ∣ k from s 31 le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    obtain ⟨r,e⟩ := ih (by omega)
    rcases Nat.even_or_odd r with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact ⟨t,by rw [e,ht,pow_succ]; ring⟩
    have u := repeatUnit k (2^(30-i)) h
    have eq : k*2^(30-i) = 2^31*t + 2^30 := by
      rw [e,ht,show 2^31*t + 2^30 = 2^30*(2*t+1) by ring,← show 2^i*2^(30-i) = 2^30 by
        rw [← pow_add,Nat.add_sub_of_le (by omega)]]
      ring
    rw [eq,powerAdd,repeatUnit _ _ full,half] at u
    exact False.elim ((show mul (1,0) (-1,0) ≠ (1,0) by decide) u)

#print axioms half
#print axioms full
#print axioms period
end V2.ZK.Honest.Trial.Domain
