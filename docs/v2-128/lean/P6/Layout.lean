import P6.Terminal

namespace V2.ZK.Concrete

def count (f : ℕ → Bool) (s n : ℕ) := ((List.range' s n).filter f).length

theorem join (f : ℕ → Bool) (s n : ℕ) :
    count f s (n+n) = count f s n + count f (s+n) n := by
  rw [count,← List.range'_append_1,List.filter_append,List.length_append]
  rfl

/-- Each leaf of the sum counts just one block of sixteen. -/
theorem sizes (f : ℕ → Bool) (n : ℕ)
    (h : count f 0 (512+512) = n) : ((List.range 1024).filter f).length = n := by
  rw [List.range_eq_range']
  exact h

theorem localCount : count inactive 32 16 = 3 ∧ count common 32 16 = 2 ∧
    count (fun j => !selected j) 32 16 = 16 := by decide


theorem splitCount (f : ℕ → Bool) (s n a b : ℕ)
    (l : count f s n = a) (r : count f (s+n) n = b) :
    count f s (n+n) = a+b := by rw [join,l,r]

private theorem inactive0 : count inactive 0 16 = 3 := by decide
private theorem inactive1 : count inactive 16 16 = 5 := by decide
private theorem inactive2 : count inactive 32 16 = 3 := by decide
private theorem inactive3 : count inactive 48 16 = 3 := by decide
private theorem inactive4 : count inactive 64 16 = 15 := by decide
private theorem inactive5 : count inactive 80 16 = 14 := by decide
private theorem inactive6 : count inactive 96 16 = 14 := by decide
private theorem inactive7 : count inactive 112 16 = 15 := by decide
private theorem inactive8 : count inactive 128 16 = 15 := by decide
private theorem inactive9 : count inactive 144 16 = 14 := by decide
private theorem inactive10 : count inactive 160 16 = 14 := by decide
private theorem inactive11 : count inactive 176 16 = 14 := by decide
private theorem inactive12 : count inactive 192 16 = 16 := by decide
private theorem inactive13 : count inactive 208 16 = 16 := by decide
private theorem inactive14 : count inactive 224 16 = 16 := by decide
private theorem inactive15 : count inactive 240 16 = 16 := by decide
private theorem inactive16 : count inactive 256 16 = 16 := by decide
private theorem inactive17 : count inactive 272 16 = 16 := by decide
private theorem inactive18 : count inactive 288 16 = 16 := by decide
private theorem inactive19 : count inactive 304 16 = 15 := by decide
private theorem inactive20 : count inactive 320 16 = 15 := by decide
private theorem inactive21 : count inactive 336 16 = 14 := by decide
private theorem inactive22 : count inactive 352 16 = 14 := by decide
private theorem inactive23 : count inactive 368 16 = 15 := by decide
private theorem inactive24 : count inactive 384 16 = 15 := by decide
private theorem inactive25 : count inactive 400 16 = 14 := by decide
private theorem inactive26 : count inactive 416 16 = 14 := by decide
private theorem inactive27 : count inactive 432 16 = 14 := by decide
private theorem inactive28 : count inactive 448 16 = 16 := by decide
private theorem inactive29 : count inactive 464 16 = 16 := by decide
private theorem inactive30 : count inactive 480 16 = 16 := by decide
private theorem inactive31 : count inactive 496 16 = 15 := by decide
private theorem inactive32 : count inactive 512 16 = 16 := by decide
private theorem inactive33 : count inactive 528 16 = 16 := by decide
private theorem inactive34 : count inactive 544 16 = 16 := by decide
private theorem inactive35 : count inactive 560 16 = 16 := by decide
private theorem inactive36 : count inactive 576 16 = 15 := by decide
private theorem inactive37 : count inactive 592 16 = 14 := by decide
private theorem inactive38 : count inactive 608 16 = 14 := by decide
private theorem inactive39 : count inactive 624 16 = 14 := by decide
private theorem inactive40 : count inactive 640 16 = 15 := by decide
private theorem inactive41 : count inactive 656 16 = 14 := by decide
private theorem inactive42 : count inactive 672 16 = 14 := by decide
private theorem inactive43 : count inactive 688 16 = 14 := by decide
private theorem inactive44 : count inactive 704 16 = 3 := by decide
private theorem inactive45 : count inactive 720 16 = 4 := by decide
private theorem inactive46 : count inactive 736 16 = 3 := by decide
private theorem inactive47 : count inactive 752 16 = 3 := by decide
private theorem inactive48 : count inactive 768 16 = 2 := by decide
private theorem inactive49 : count inactive 784 16 = 3 := by decide
private theorem inactive50 : count inactive 800 16 = 3 := by decide
private theorem inactive51 : count inactive 816 16 = 4 := by decide
private theorem inactive52 : count inactive 832 16 = 15 := by decide
private theorem inactive53 : count inactive 848 16 = 14 := by decide
private theorem inactive54 : count inactive 864 16 = 14 := by decide
private theorem inactive55 : count inactive 880 16 = 15 := by decide
private theorem inactive56 : count inactive 896 16 = 15 := by decide
private theorem inactive57 : count inactive 912 16 = 14 := by decide
private theorem inactive58 : count inactive 928 16 = 14 := by decide
private theorem inactive59 : count inactive 944 16 = 15 := by decide
private theorem inactive60 : count inactive 960 16 = 16 := by decide
private theorem inactive61 : count inactive 976 16 = 16 := by decide
private theorem inactive62 : count inactive 992 16 = 16 := by decide
private theorem inactive63 : count inactive 1008 16 = 16 := by decide

theorem inactiveSize : ((List.range 1024).filter inactive).length = 817 :=
  sizes _ _ (splitCount _ 0 512 _ _ (splitCount _ 0 256 _ _ (splitCount _ 0 128 _ _ (splitCount _ 0 64 _ _ (splitCount _ 0 32 _ _ (splitCount _ 0 16 _ _ inactive0 inactive1) (splitCount _ 32 16 _ _ inactive2 inactive3)) (splitCount _ 64 32 _ _ (splitCount _ 64 16 _ _ inactive4 inactive5) (splitCount _ 96 16 _ _ inactive6 inactive7))) (splitCount _ 128 64 _ _ (splitCount _ 128 32 _ _ (splitCount _ 128 16 _ _ inactive8 inactive9) (splitCount _ 160 16 _ _ inactive10 inactive11)) (splitCount _ 192 32 _ _ (splitCount _ 192 16 _ _ inactive12 inactive13) (splitCount _ 224 16 _ _ inactive14 inactive15)))) (splitCount _ 256 128 _ _ (splitCount _ 256 64 _ _ (splitCount _ 256 32 _ _ (splitCount _ 256 16 _ _ inactive16 inactive17) (splitCount _ 288 16 _ _ inactive18 inactive19)) (splitCount _ 320 32 _ _ (splitCount _ 320 16 _ _ inactive20 inactive21) (splitCount _ 352 16 _ _ inactive22 inactive23))) (splitCount _ 384 64 _ _ (splitCount _ 384 32 _ _ (splitCount _ 384 16 _ _ inactive24 inactive25) (splitCount _ 416 16 _ _ inactive26 inactive27)) (splitCount _ 448 32 _ _ (splitCount _ 448 16 _ _ inactive28 inactive29) (splitCount _ 480 16 _ _ inactive30 inactive31))))) (splitCount _ 512 256 _ _ (splitCount _ 512 128 _ _ (splitCount _ 512 64 _ _ (splitCount _ 512 32 _ _ (splitCount _ 512 16 _ _ inactive32 inactive33) (splitCount _ 544 16 _ _ inactive34 inactive35)) (splitCount _ 576 32 _ _ (splitCount _ 576 16 _ _ inactive36 inactive37) (splitCount _ 608 16 _ _ inactive38 inactive39))) (splitCount _ 640 64 _ _ (splitCount _ 640 32 _ _ (splitCount _ 640 16 _ _ inactive40 inactive41) (splitCount _ 672 16 _ _ inactive42 inactive43)) (splitCount _ 704 32 _ _ (splitCount _ 704 16 _ _ inactive44 inactive45) (splitCount _ 736 16 _ _ inactive46 inactive47)))) (splitCount _ 768 128 _ _ (splitCount _ 768 64 _ _ (splitCount _ 768 32 _ _ (splitCount _ 768 16 _ _ inactive48 inactive49) (splitCount _ 800 16 _ _ inactive50 inactive51)) (splitCount _ 832 32 _ _ (splitCount _ 832 16 _ _ inactive52 inactive53) (splitCount _ 864 16 _ _ inactive54 inactive55))) (splitCount _ 896 64 _ _ (splitCount _ 896 32 _ _ (splitCount _ 896 16 _ _ inactive56 inactive57) (splitCount _ 928 16 _ _ inactive58 inactive59)) (splitCount _ 960 32 _ _ (splitCount _ 960 16 _ _ inactive60 inactive61) (splitCount _ 992 16 _ _ inactive62 inactive63))))))

private theorem common0 : count common 0 16 = 1 := by decide
private theorem common1 : count common 16 16 = 2 := by decide
private theorem common2 : count common 32 16 = 2 := by decide
private theorem common3 : count common 48 16 = 1 := by decide
private theorem common4 : count common 64 16 = 0 := by decide
private theorem common5 : count common 80 16 = 0 := by decide
private theorem common6 : count common 96 16 = 0 := by decide
private theorem common7 : count common 112 16 = 0 := by decide
private theorem common8 : count common 128 16 = 0 := by decide
private theorem common9 : count common 144 16 = 0 := by decide
private theorem common10 : count common 160 16 = 0 := by decide
private theorem common11 : count common 176 16 = 0 := by decide
private theorem common12 : count common 192 16 = 1 := by decide
private theorem common13 : count common 208 16 = 2 := by decide
private theorem common14 : count common 224 16 = 2 := by decide
private theorem common15 : count common 240 16 = 1 := by decide
private theorem common16 : count common 256 16 = 1 := by decide
private theorem common17 : count common 272 16 = 2 := by decide
private theorem common18 : count common 288 16 = 2 := by decide
private theorem common19 : count common 304 16 = 1 := by decide
private theorem common20 : count common 320 16 = 0 := by decide
private theorem common21 : count common 336 16 = 0 := by decide
private theorem common22 : count common 352 16 = 0 := by decide
private theorem common23 : count common 368 16 = 0 := by decide
private theorem common24 : count common 384 16 = 0 := by decide
private theorem common25 : count common 400 16 = 0 := by decide
private theorem common26 : count common 416 16 = 0 := by decide
private theorem common27 : count common 432 16 = 0 := by decide
private theorem common28 : count common 448 16 = 1 := by decide
private theorem common29 : count common 464 16 = 2 := by decide
private theorem common30 : count common 480 16 = 2 := by decide
private theorem common31 : count common 496 16 = 1 := by decide
private theorem common32 : count common 512 16 = 1 := by decide
private theorem common33 : count common 528 16 = 2 := by decide
private theorem common34 : count common 544 16 = 2 := by decide
private theorem common35 : count common 560 16 = 1 := by decide
private theorem common36 : count common 576 16 = 0 := by decide
private theorem common37 : count common 592 16 = 0 := by decide
private theorem common38 : count common 608 16 = 0 := by decide
private theorem common39 : count common 624 16 = 0 := by decide
private theorem common40 : count common 640 16 = 0 := by decide
private theorem common41 : count common 656 16 = 0 := by decide
private theorem common42 : count common 672 16 = 0 := by decide
private theorem common43 : count common 688 16 = 0 := by decide
private theorem common44 : count common 704 16 = 1 := by decide
private theorem common45 : count common 720 16 = 2 := by decide
private theorem common46 : count common 736 16 = 2 := by decide
private theorem common47 : count common 752 16 = 2 := by decide
private theorem common48 : count common 768 16 = 1 := by decide
private theorem common49 : count common 784 16 = 2 := by decide
private theorem common50 : count common 800 16 = 2 := by decide
private theorem common51 : count common 816 16 = 1 := by decide
private theorem common52 : count common 832 16 = 15 := by decide
private theorem common53 : count common 848 16 = 14 := by decide
private theorem common54 : count common 864 16 = 14 := by decide
private theorem common55 : count common 880 16 = 15 := by decide
private theorem common56 : count common 896 16 = 15 := by decide
private theorem common57 : count common 912 16 = 14 := by decide
private theorem common58 : count common 928 16 = 14 := by decide
private theorem common59 : count common 944 16 = 14 := by decide
private theorem common60 : count common 960 16 = 16 := by decide
private theorem common61 : count common 976 16 = 16 := by decide
private theorem common62 : count common 992 16 = 16 := by decide
private theorem common63 : count common 1008 16 = 15 := by decide

theorem commonSize : ((List.range 1024).filter common).length = 221 :=
  sizes _ _ (splitCount _ 0 512 _ _ (splitCount _ 0 256 _ _ (splitCount _ 0 128 _ _ (splitCount _ 0 64 _ _ (splitCount _ 0 32 _ _ (splitCount _ 0 16 _ _ common0 common1) (splitCount _ 32 16 _ _ common2 common3)) (splitCount _ 64 32 _ _ (splitCount _ 64 16 _ _ common4 common5) (splitCount _ 96 16 _ _ common6 common7))) (splitCount _ 128 64 _ _ (splitCount _ 128 32 _ _ (splitCount _ 128 16 _ _ common8 common9) (splitCount _ 160 16 _ _ common10 common11)) (splitCount _ 192 32 _ _ (splitCount _ 192 16 _ _ common12 common13) (splitCount _ 224 16 _ _ common14 common15)))) (splitCount _ 256 128 _ _ (splitCount _ 256 64 _ _ (splitCount _ 256 32 _ _ (splitCount _ 256 16 _ _ common16 common17) (splitCount _ 288 16 _ _ common18 common19)) (splitCount _ 320 32 _ _ (splitCount _ 320 16 _ _ common20 common21) (splitCount _ 352 16 _ _ common22 common23))) (splitCount _ 384 64 _ _ (splitCount _ 384 32 _ _ (splitCount _ 384 16 _ _ common24 common25) (splitCount _ 416 16 _ _ common26 common27)) (splitCount _ 448 32 _ _ (splitCount _ 448 16 _ _ common28 common29) (splitCount _ 480 16 _ _ common30 common31))))) (splitCount _ 512 256 _ _ (splitCount _ 512 128 _ _ (splitCount _ 512 64 _ _ (splitCount _ 512 32 _ _ (splitCount _ 512 16 _ _ common32 common33) (splitCount _ 544 16 _ _ common34 common35)) (splitCount _ 576 32 _ _ (splitCount _ 576 16 _ _ common36 common37) (splitCount _ 608 16 _ _ common38 common39))) (splitCount _ 640 64 _ _ (splitCount _ 640 32 _ _ (splitCount _ 640 16 _ _ common40 common41) (splitCount _ 672 16 _ _ common42 common43)) (splitCount _ 704 32 _ _ (splitCount _ 704 16 _ _ common44 common45) (splitCount _ 736 16 _ _ common46 common47)))) (splitCount _ 768 128 _ _ (splitCount _ 768 64 _ _ (splitCount _ 768 32 _ _ (splitCount _ 768 16 _ _ common48 common49) (splitCount _ 800 16 _ _ common50 common51)) (splitCount _ 832 32 _ _ (splitCount _ 832 16 _ _ common52 common53) (splitCount _ 864 16 _ _ common54 common55))) (splitCount _ 896 64 _ _ (splitCount _ 896 32 _ _ (splitCount _ 896 16 _ _ common56 common57) (splitCount _ 928 16 _ _ common58 common59)) (splitCount _ 960 32 _ _ (splitCount _ 960 16 _ _ common60 common61) (splitCount _ 992 16 _ _ common62 common63))))))

private theorem spare0 : count (fun j => !selected j) 0 16 = 16 := by decide
private theorem spare1 : count (fun j => !selected j) 16 16 = 16 := by decide
private theorem spare2 : count (fun j => !selected j) 32 16 = 16 := by decide
private theorem spare3 : count (fun j => !selected j) 48 16 = 16 := by decide
private theorem spare4 : count (fun j => !selected j) 64 16 = 2 := by decide
private theorem spare5 : count (fun j => !selected j) 80 16 = 2 := by decide
private theorem spare6 : count (fun j => !selected j) 96 16 = 2 := by decide
private theorem spare7 : count (fun j => !selected j) 112 16 = 2 := by decide
private theorem spare8 : count (fun j => !selected j) 128 16 = 2 := by decide
private theorem spare9 : count (fun j => !selected j) 144 16 = 2 := by decide
private theorem spare10 : count (fun j => !selected j) 160 16 = 2 := by decide
private theorem spare11 : count (fun j => !selected j) 176 16 = 2 := by decide
private theorem spare12 : count (fun j => !selected j) 192 16 = 2 := by decide
private theorem spare13 : count (fun j => !selected j) 208 16 = 2 := by decide
private theorem spare14 : count (fun j => !selected j) 224 16 = 2 := by decide
private theorem spare15 : count (fun j => !selected j) 240 16 = 2 := by decide
private theorem spare16 : count (fun j => !selected j) 256 16 = 2 := by decide
private theorem spare17 : count (fun j => !selected j) 272 16 = 2 := by decide
private theorem spare18 : count (fun j => !selected j) 288 16 = 2 := by decide
private theorem spare19 : count (fun j => !selected j) 304 16 = 2 := by decide
private theorem spare20 : count (fun j => !selected j) 320 16 = 16 := by decide
private theorem spare21 : count (fun j => !selected j) 336 16 = 16 := by decide
private theorem spare22 : count (fun j => !selected j) 352 16 = 16 := by decide
private theorem spare23 : count (fun j => !selected j) 368 16 = 16 := by decide
private theorem spare24 : count (fun j => !selected j) 384 16 = 16 := by decide
private theorem spare25 : count (fun j => !selected j) 400 16 = 16 := by decide
private theorem spare26 : count (fun j => !selected j) 416 16 = 16 := by decide
private theorem spare27 : count (fun j => !selected j) 432 16 = 16 := by decide
private theorem spare28 : count (fun j => !selected j) 448 16 = 16 := by decide
private theorem spare29 : count (fun j => !selected j) 464 16 = 16 := by decide
private theorem spare30 : count (fun j => !selected j) 480 16 = 16 := by decide
private theorem spare31 : count (fun j => !selected j) 496 16 = 16 := by decide
private theorem spare32 : count (fun j => !selected j) 512 16 = 16 := by decide
private theorem spare33 : count (fun j => !selected j) 528 16 = 16 := by decide
private theorem spare34 : count (fun j => !selected j) 544 16 = 16 := by decide
private theorem spare35 : count (fun j => !selected j) 560 16 = 16 := by decide
private theorem spare36 : count (fun j => !selected j) 576 16 = 16 := by decide
private theorem spare37 : count (fun j => !selected j) 592 16 = 16 := by decide
private theorem spare38 : count (fun j => !selected j) 608 16 = 16 := by decide
private theorem spare39 : count (fun j => !selected j) 624 16 = 16 := by decide
private theorem spare40 : count (fun j => !selected j) 640 16 = 16 := by decide
private theorem spare41 : count (fun j => !selected j) 656 16 = 16 := by decide
private theorem spare42 : count (fun j => !selected j) 672 16 = 16 := by decide
private theorem spare43 : count (fun j => !selected j) 688 16 = 16 := by decide
private theorem spare44 : count (fun j => !selected j) 704 16 = 16 := by decide
private theorem spare45 : count (fun j => !selected j) 720 16 = 16 := by decide
private theorem spare46 : count (fun j => !selected j) 736 16 = 16 := by decide
private theorem spare47 : count (fun j => !selected j) 752 16 = 16 := by decide
private theorem spare48 : count (fun j => !selected j) 768 16 = 16 := by decide
private theorem spare49 : count (fun j => !selected j) 784 16 = 16 := by decide
private theorem spare50 : count (fun j => !selected j) 800 16 = 16 := by decide
private theorem spare51 : count (fun j => !selected j) 816 16 = 16 := by decide
private theorem spare52 : count (fun j => !selected j) 832 16 = 16 := by decide
private theorem spare53 : count (fun j => !selected j) 848 16 = 16 := by decide
private theorem spare54 : count (fun j => !selected j) 864 16 = 16 := by decide
private theorem spare55 : count (fun j => !selected j) 880 16 = 16 := by decide
private theorem spare56 : count (fun j => !selected j) 896 16 = 16 := by decide
private theorem spare57 : count (fun j => !selected j) 912 16 = 16 := by decide
private theorem spare58 : count (fun j => !selected j) 928 16 = 16 := by decide
private theorem spare59 : count (fun j => !selected j) 944 16 = 16 := by decide
private theorem spare60 : count (fun j => !selected j) 960 16 = 2 := by decide
private theorem spare61 : count (fun j => !selected j) 976 16 = 2 := by decide
private theorem spare62 : count (fun j => !selected j) 992 16 = 2 := by decide
private theorem spare63 : count (fun j => !selected j) 1008 16 = 2 := by decide

theorem spareSize : ((List.range 1024).filter (fun j => !selected j)).length = 744 :=
  sizes _ _ (splitCount _ 0 512 _ _ (splitCount _ 0 256 _ _ (splitCount _ 0 128 _ _ (splitCount _ 0 64 _ _ (splitCount _ 0 32 _ _ (splitCount _ 0 16 _ _ spare0 spare1) (splitCount _ 32 16 _ _ spare2 spare3)) (splitCount _ 64 32 _ _ (splitCount _ 64 16 _ _ spare4 spare5) (splitCount _ 96 16 _ _ spare6 spare7))) (splitCount _ 128 64 _ _ (splitCount _ 128 32 _ _ (splitCount _ 128 16 _ _ spare8 spare9) (splitCount _ 160 16 _ _ spare10 spare11)) (splitCount _ 192 32 _ _ (splitCount _ 192 16 _ _ spare12 spare13) (splitCount _ 224 16 _ _ spare14 spare15)))) (splitCount _ 256 128 _ _ (splitCount _ 256 64 _ _ (splitCount _ 256 32 _ _ (splitCount _ 256 16 _ _ spare16 spare17) (splitCount _ 288 16 _ _ spare18 spare19)) (splitCount _ 320 32 _ _ (splitCount _ 320 16 _ _ spare20 spare21) (splitCount _ 352 16 _ _ spare22 spare23))) (splitCount _ 384 64 _ _ (splitCount _ 384 32 _ _ (splitCount _ 384 16 _ _ spare24 spare25) (splitCount _ 416 16 _ _ spare26 spare27)) (splitCount _ 448 32 _ _ (splitCount _ 448 16 _ _ spare28 spare29) (splitCount _ 480 16 _ _ spare30 spare31))))) (splitCount _ 512 256 _ _ (splitCount _ 512 128 _ _ (splitCount _ 512 64 _ _ (splitCount _ 512 32 _ _ (splitCount _ 512 16 _ _ spare32 spare33) (splitCount _ 544 16 _ _ spare34 spare35)) (splitCount _ 576 32 _ _ (splitCount _ 576 16 _ _ spare36 spare37) (splitCount _ 608 16 _ _ spare38 spare39))) (splitCount _ 640 64 _ _ (splitCount _ 640 32 _ _ (splitCount _ 640 16 _ _ spare40 spare41) (splitCount _ 672 16 _ _ spare42 spare43)) (splitCount _ 704 32 _ _ (splitCount _ 704 16 _ _ spare44 spare45) (splitCount _ 736 16 _ _ spare46 spare47)))) (splitCount _ 768 128 _ _ (splitCount _ 768 64 _ _ (splitCount _ 768 32 _ _ (splitCount _ 768 16 _ _ spare48 spare49) (splitCount _ 800 16 _ _ spare50 spare51)) (splitCount _ 832 32 _ _ (splitCount _ 832 16 _ _ spare52 spare53) (splitCount _ 864 16 _ _ spare54 spare55))) (splitCount _ 896 64 _ _ (splitCount _ 896 32 _ _ (splitCount _ 896 16 _ _ spare56 spare57) (splitCount _ 928 16 _ _ spare58 spare59)) (splitCount _ 960 32 _ _ (splitCount _ 960 16 _ _ spare60 spare61) (splitCount _ 992 16 _ _ spare62 spare63))))))

private theorem active0 : count (fun j => !inactive j) 0 16 = 13 := by decide
private theorem active1 : count (fun j => !inactive j) 16 16 = 11 := by decide
private theorem active2 : count (fun j => !inactive j) 32 16 = 13 := by decide
private theorem active3 : count (fun j => !inactive j) 48 16 = 13 := by decide
private theorem active4 : count (fun j => !inactive j) 64 16 = 1 := by decide
private theorem active5 : count (fun j => !inactive j) 80 16 = 2 := by decide
private theorem active6 : count (fun j => !inactive j) 96 16 = 2 := by decide
private theorem active7 : count (fun j => !inactive j) 112 16 = 1 := by decide
private theorem active8 : count (fun j => !inactive j) 128 16 = 1 := by decide
private theorem active9 : count (fun j => !inactive j) 144 16 = 2 := by decide
private theorem active10 : count (fun j => !inactive j) 160 16 = 2 := by decide
private theorem active11 : count (fun j => !inactive j) 176 16 = 2 := by decide
private theorem active12 : count (fun j => !inactive j) 192 16 = 0 := by decide
private theorem active13 : count (fun j => !inactive j) 208 16 = 0 := by decide
private theorem active14 : count (fun j => !inactive j) 224 16 = 0 := by decide
private theorem active15 : count (fun j => !inactive j) 240 16 = 0 := by decide
private theorem active16 : count (fun j => !inactive j) 256 16 = 0 := by decide
private theorem active17 : count (fun j => !inactive j) 272 16 = 0 := by decide
private theorem active18 : count (fun j => !inactive j) 288 16 = 0 := by decide
private theorem active19 : count (fun j => !inactive j) 304 16 = 1 := by decide
private theorem active20 : count (fun j => !inactive j) 320 16 = 1 := by decide
private theorem active21 : count (fun j => !inactive j) 336 16 = 2 := by decide
private theorem active22 : count (fun j => !inactive j) 352 16 = 2 := by decide
private theorem active23 : count (fun j => !inactive j) 368 16 = 1 := by decide
private theorem active24 : count (fun j => !inactive j) 384 16 = 1 := by decide
private theorem active25 : count (fun j => !inactive j) 400 16 = 2 := by decide
private theorem active26 : count (fun j => !inactive j) 416 16 = 2 := by decide
private theorem active27 : count (fun j => !inactive j) 432 16 = 2 := by decide
private theorem active28 : count (fun j => !inactive j) 448 16 = 0 := by decide
private theorem active29 : count (fun j => !inactive j) 464 16 = 0 := by decide
private theorem active30 : count (fun j => !inactive j) 480 16 = 0 := by decide
private theorem active31 : count (fun j => !inactive j) 496 16 = 1 := by decide
private theorem active32 : count (fun j => !inactive j) 512 16 = 0 := by decide
private theorem active33 : count (fun j => !inactive j) 528 16 = 0 := by decide
private theorem active34 : count (fun j => !inactive j) 544 16 = 0 := by decide
private theorem active35 : count (fun j => !inactive j) 560 16 = 0 := by decide
private theorem active36 : count (fun j => !inactive j) 576 16 = 1 := by decide
private theorem active37 : count (fun j => !inactive j) 592 16 = 2 := by decide
private theorem active38 : count (fun j => !inactive j) 608 16 = 2 := by decide
private theorem active39 : count (fun j => !inactive j) 624 16 = 2 := by decide
private theorem active40 : count (fun j => !inactive j) 640 16 = 1 := by decide
private theorem active41 : count (fun j => !inactive j) 656 16 = 2 := by decide
private theorem active42 : count (fun j => !inactive j) 672 16 = 2 := by decide
private theorem active43 : count (fun j => !inactive j) 688 16 = 2 := by decide
private theorem active44 : count (fun j => !inactive j) 704 16 = 13 := by decide
private theorem active45 : count (fun j => !inactive j) 720 16 = 12 := by decide
private theorem active46 : count (fun j => !inactive j) 736 16 = 13 := by decide
private theorem active47 : count (fun j => !inactive j) 752 16 = 13 := by decide
private theorem active48 : count (fun j => !inactive j) 768 16 = 14 := by decide
private theorem active49 : count (fun j => !inactive j) 784 16 = 13 := by decide
private theorem active50 : count (fun j => !inactive j) 800 16 = 13 := by decide
private theorem active51 : count (fun j => !inactive j) 816 16 = 12 := by decide
private theorem active52 : count (fun j => !inactive j) 832 16 = 1 := by decide
private theorem active53 : count (fun j => !inactive j) 848 16 = 2 := by decide
private theorem active54 : count (fun j => !inactive j) 864 16 = 2 := by decide
private theorem active55 : count (fun j => !inactive j) 880 16 = 1 := by decide
private theorem active56 : count (fun j => !inactive j) 896 16 = 1 := by decide
private theorem active57 : count (fun j => !inactive j) 912 16 = 2 := by decide
private theorem active58 : count (fun j => !inactive j) 928 16 = 2 := by decide
private theorem active59 : count (fun j => !inactive j) 944 16 = 1 := by decide
private theorem active60 : count (fun j => !inactive j) 960 16 = 0 := by decide
private theorem active61 : count (fun j => !inactive j) 976 16 = 0 := by decide
private theorem active62 : count (fun j => !inactive j) 992 16 = 0 := by decide
private theorem active63 : count (fun j => !inactive j) 1008 16 = 0 := by decide

theorem activeSize : ((List.range 1024).filter (fun j => !inactive j)).length = 207 :=
  sizes _ _ (splitCount _ 0 512 _ _ (splitCount _ 0 256 _ _ (splitCount _ 0 128 _ _ (splitCount _ 0 64 _ _ (splitCount _ 0 32 _ _ (splitCount _ 0 16 _ _ active0 active1) (splitCount _ 32 16 _ _ active2 active3)) (splitCount _ 64 32 _ _ (splitCount _ 64 16 _ _ active4 active5) (splitCount _ 96 16 _ _ active6 active7))) (splitCount _ 128 64 _ _ (splitCount _ 128 32 _ _ (splitCount _ 128 16 _ _ active8 active9) (splitCount _ 160 16 _ _ active10 active11)) (splitCount _ 192 32 _ _ (splitCount _ 192 16 _ _ active12 active13) (splitCount _ 224 16 _ _ active14 active15)))) (splitCount _ 256 128 _ _ (splitCount _ 256 64 _ _ (splitCount _ 256 32 _ _ (splitCount _ 256 16 _ _ active16 active17) (splitCount _ 288 16 _ _ active18 active19)) (splitCount _ 320 32 _ _ (splitCount _ 320 16 _ _ active20 active21) (splitCount _ 352 16 _ _ active22 active23))) (splitCount _ 384 64 _ _ (splitCount _ 384 32 _ _ (splitCount _ 384 16 _ _ active24 active25) (splitCount _ 416 16 _ _ active26 active27)) (splitCount _ 448 32 _ _ (splitCount _ 448 16 _ _ active28 active29) (splitCount _ 480 16 _ _ active30 active31))))) (splitCount _ 512 256 _ _ (splitCount _ 512 128 _ _ (splitCount _ 512 64 _ _ (splitCount _ 512 32 _ _ (splitCount _ 512 16 _ _ active32 active33) (splitCount _ 544 16 _ _ active34 active35)) (splitCount _ 576 32 _ _ (splitCount _ 576 16 _ _ active36 active37) (splitCount _ 608 16 _ _ active38 active39))) (splitCount _ 640 64 _ _ (splitCount _ 640 32 _ _ (splitCount _ 640 16 _ _ active40 active41) (splitCount _ 672 16 _ _ active42 active43)) (splitCount _ 704 32 _ _ (splitCount _ 704 16 _ _ active44 active45) (splitCount _ 736 16 _ _ active46 active47)))) (splitCount _ 768 128 _ _ (splitCount _ 768 64 _ _ (splitCount _ 768 32 _ _ (splitCount _ 768 16 _ _ active48 active49) (splitCount _ 800 16 _ _ active50 active51)) (splitCount _ 832 32 _ _ (splitCount _ 832 16 _ _ active52 active53) (splitCount _ 864 16 _ _ active54 active55))) (splitCount _ 896 64 _ _ (splitCount _ 896 32 _ _ (splitCount _ 896 16 _ _ active56 active57) (splitCount _ 928 16 _ _ active58 active59)) (splitCount _ 960 32 _ _ (splitCount _ 960 16 _ _ active60 active61) (splitCount _ 992 16 _ _ active62 active63))))))

theorem member {f : ℕ → Bool} {n j : ℕ} (sz : ((List.range 1024).filter f).length = n)
    (lt : j < 1024) (h : f j) : ∃ k : Fin n, column f k = j := by
  have mem := List.mem_filter.mpr ⟨List.mem_range.mpr lt,h⟩
  obtain ⟨k,le,e⟩ := List.getElem_of_mem mem
  exact ⟨⟨k,le.trans_eq sz⟩,by simp only [column,List.getElem?_eq_getElem le,e,Option.getD_some]⟩

#print axioms join
#print axioms inactiveSize
#print axioms commonSize
#print axioms spareSize
#print axioms activeSize
#print axioms member
end V2.ZK.Concrete
