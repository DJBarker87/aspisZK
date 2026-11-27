import TraceReadsP
/- Pass 36 pivot port of lean/TraceCopyCoverage.lean (sha256 ee54c647e9a1a92f): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/
noncomputable section
namespace PTOP.TraceCopyCoverageP
variable (pivot : Fin 10 → Bool)
open TraceReadsP
attribute [local instance] Classical.propDecidable Classical.decEq

def bound (p : Fin 14) : ℕ :=
  match p.val with
  | 0 => 15 | 1 => 7 | 2 => 7 | 3 => 5 | 4 => 1 | 5 => 7
  | 6 => 0 | 7 => 10 | 8 => 1 | 9 => 2 | 10 => 15 | 11 => 9 | 12 => 8 | _ => 15

theorem pattern0_bound (i : Fin 16) (h : (R0P.copyPatterns 0).kinds i=1) :
    ((R0P.copyPatterns 0).columns i).val ≤ bound 0 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern0,bound] at *

theorem pattern1_bound (i : Fin 16) (h : (R0P.copyPatterns 1).kinds i=1) :
    ((R0P.copyPatterns 1).columns i).val ≤ bound 1 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern1,bound] at *

theorem pattern2_bound (i : Fin 16) (h : (R0P.copyPatterns 2).kinds i=1) :
    ((R0P.copyPatterns 2).columns i).val ≤ bound 2 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern2,bound] at *

theorem pattern3_bound (i : Fin 16) (h : (R0P.copyPatterns 3).kinds i=1) :
    ((R0P.copyPatterns 3).columns i).val ≤ bound 3 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern3,bound] at *

theorem pattern4_bound (i : Fin 16) (h : (R0P.copyPatterns 4).kinds i=1) :
    ((R0P.copyPatterns 4).columns i).val ≤ bound 4 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern4,bound] at *

theorem pattern5_bound (i : Fin 16) (h : (R0P.copyPatterns 5).kinds i=1) :
    ((R0P.copyPatterns 5).columns i).val ≤ bound 5 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern5,bound] at *

theorem pattern6_bound (i : Fin 16) (h : (R0P.copyPatterns 6).kinds i=1) :
    ((R0P.copyPatterns 6).columns i).val ≤ bound 6 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern6,bound] at *

theorem pattern7_bound (i : Fin 16) (h : (R0P.copyPatterns 7).kinds i=1) :
    ((R0P.copyPatterns 7).columns i).val ≤ bound 7 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern7,bound] at *

theorem pattern8_bound (i : Fin 16) (h : (R0P.copyPatterns 8).kinds i=1) :
    ((R0P.copyPatterns 8).columns i).val ≤ bound 8 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern8,bound] at *

theorem pattern9_bound (i : Fin 16) (h : (R0P.copyPatterns 9).kinds i=1) :
    ((R0P.copyPatterns 9).columns i).val ≤ bound 9 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern9,bound] at *

theorem pattern10_bound (i : Fin 16) (h : (R0P.copyPatterns 10).kinds i=1) :
    ((R0P.copyPatterns 10).columns i).val ≤ bound 10 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern10,bound] at *

theorem pattern11_bound (i : Fin 16) (h : (R0P.copyPatterns 11).kinds i=1) :
    ((R0P.copyPatterns 11).columns i).val ≤ bound 11 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern11,bound] at *

theorem pattern12_bound (i : Fin 16) (h : (R0P.copyPatterns 12).kinds i=1) :
    ((R0P.copyPatterns 12).columns i).val ≤ bound 12 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern12,bound] at *

theorem pattern13_bound (i : Fin 16) (h : (R0P.copyPatterns 13).kinds i=1) :
    ((R0P.copyPatterns 13).columns i).val ≤ bound 13 := by
  fin_cases i <;> norm_num [R0P.copyPatterns,R0P.copyPattern13,bound] at *

theorem pattern_bound (p : Fin 14) (i : Fin 16) (h : (R0P.copyPatterns p).kinds i=1) :
    ((R0P.copyPatterns p).columns i).val ≤ bound p := by
  fin_cases p
  · exact pattern0_bound i h
  · exact pattern1_bound i h
  · exact pattern2_bound i h
  · exact pattern3_bound i h
  · exact pattern4_bound i h
  · exact pattern5_bound i h
  · exact pattern6_bound i h
  · exact pattern7_bound i h
  · exact pattern8_bound i h
  · exact pattern9_bound i h
  · exact pattern10_bound i h
  · exact pattern11_bound i h
  · exact pattern12_bound i h
  · exact pattern13_bound i h

def EndpointBound (e : R0P.CopyEndpoint) : Prop :=
  ∀ l : Fin 16, l.val ≤ bound e.pattern → SelectedAt e.row.val 0 l.val

def LinkBound (e : R0P.CopyLink) : Prop := EndpointBound e.producer ∧ EndpointBound e.consumer

theorem copyLinksBeforePositivity_0_p : EndpointBound ⟨27,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 27 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_0_c : EndpointBound ⟨32,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 32 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_1_p : EndpointBound ⟨43,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 43 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_1_c : EndpointBound ⟨48,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 48 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_2_p : EndpointBound ⟨411,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 411 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_2_c : EndpointBound ⟨416,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 416 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_3_p : EndpointBound ⟨443,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 443 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_3_c : EndpointBound ⟨448,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 448 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_4_p : EndpointBound ⟨459,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 459 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_4_c : EndpointBound ⟨464,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 464 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_5_p : EndpointBound ⟨491,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 491 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_5_c : EndpointBound ⟨496,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 496 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_6_p : EndpointBound ⟨507,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 507 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_6_c : EndpointBound ⟨512,0,0⟩ := by
  intro l hl
  change l.val ≤ bound 0 at hl
  norm_num [bound] at hl
  change SelectedAt 512 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_7_p : EndpointBound ⟨11,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 11 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_7_c : EndpointBound ⟨28,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 28 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_8_p : EndpointBound ⟨12,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 12 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_8_c : EndpointBound ⟨412,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 412 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_9_p : EndpointBound ⟨44,0,2⟩ := by
  intro l hl
  change l.val ≤ bound 2 at hl
  norm_num [bound] at hl
  change SelectedAt 44 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_9_c : EndpointBound ⟨428,0,3⟩ := by
  intro l hl
  change l.val ≤ bound 3 at hl
  norm_num [bound] at hl
  change SelectedAt 428 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_10_p : EndpointBound ⟨60,0,4⟩ := by
  intro l hl
  change l.val ≤ bound 4 at hl
  norm_num [bound] at hl
  change SelectedAt 60 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_10_c : EndpointBound ⟨428,0,5⟩ := by
  intro l hl
  change l.val ≤ bound 5 at hl
  norm_num [bound] at hl
  change SelectedAt 428 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_11_p : EndpointBound ⟨44,0,6⟩ := by
  intro l hl
  change l.val ≤ bound 6 at hl
  norm_num [bound] at hl
  change SelectedAt 44 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_11_c : EndpointBound ⟨1008,0,7⟩ := by
  intro l hl
  change l.val ≤ bound 7 at hl
  norm_num [bound] at hl
  change SelectedAt 1008 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_12_p : EndpointBound ⟨460,0,6⟩ := by
  intro l hl
  change l.val ≤ bound 6 at hl
  norm_num [bound] at hl
  change SelectedAt 460 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_12_c : EndpointBound ⟨1010,0,7⟩ := by
  intro l hl
  change l.val ≤ bound 7 at hl
  norm_num [bound] at hl
  change SelectedAt 1010 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_13_p : EndpointBound ⟨508,0,6⟩ := by
  intro l hl
  change l.val ≤ bound 6 at hl
  norm_num [bound] at hl
  change SelectedAt 508 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_13_c : EndpointBound ⟨1012,0,7⟩ := by
  intro l hl
  change l.val ≤ bound 7 at hl
  norm_num [bound] at hl
  change SelectedAt 1012 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksBeforePositivity_covered : ∀ link ∈ R0P.copyLinksBeforePositivity, LinkBound link := by
  simp only [R0P.copyLinksBeforePositivity,List.forall_mem_cons,List.forall_mem_nil,and_true,List.forall_mem_singleton]
  exact ⟨⟨copyLinksBeforePositivity_0_p,copyLinksBeforePositivity_0_c⟩,⟨⟨copyLinksBeforePositivity_1_p,copyLinksBeforePositivity_1_c⟩,⟨⟨copyLinksBeforePositivity_2_p,copyLinksBeforePositivity_2_c⟩,⟨⟨copyLinksBeforePositivity_3_p,copyLinksBeforePositivity_3_c⟩,⟨⟨copyLinksBeforePositivity_4_p,copyLinksBeforePositivity_4_c⟩,⟨⟨copyLinksBeforePositivity_5_p,copyLinksBeforePositivity_5_c⟩,⟨⟨copyLinksBeforePositivity_6_p,copyLinksBeforePositivity_6_c⟩,⟨⟨copyLinksBeforePositivity_7_p,copyLinksBeforePositivity_7_c⟩,⟨⟨copyLinksBeforePositivity_8_p,copyLinksBeforePositivity_8_c⟩,⟨⟨copyLinksBeforePositivity_9_p,copyLinksBeforePositivity_9_c⟩,⟨⟨copyLinksBeforePositivity_10_p,copyLinksBeforePositivity_10_c⟩,⟨⟨copyLinksBeforePositivity_11_p,copyLinksBeforePositivity_11_c⟩,⟨⟨copyLinksBeforePositivity_12_p,copyLinksBeforePositivity_12_c⟩,⟨⟨copyLinksBeforePositivity_13_p,copyLinksBeforePositivity_13_c⟩,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem copyPositivityLinks_0_p : EndpointBound ⟨1008,0,7⟩ := by
  intro l hl
  change l.val ≤ bound 7 at hl
  norm_num [bound] at hl
  change SelectedAt 1008 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyPositivityLinks_0_c : EndpointBound ⟨1014,0,6⟩ := by
  intro l hl
  change l.val ≤ bound 6 at hl
  norm_num [bound] at hl
  change SelectedAt 1014 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyPositivityLinks_1_p : EndpointBound ⟨1010,0,7⟩ := by
  intro l hl
  change l.val ≤ bound 7 at hl
  norm_num [bound] at hl
  change SelectedAt 1010 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyPositivityLinks_1_c : EndpointBound ⟨1014,0,8⟩ := by
  intro l hl
  change l.val ≤ bound 8 at hl
  norm_num [bound] at hl
  change SelectedAt 1014 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyPositivityLinks_2_p : EndpointBound ⟨1012,0,7⟩ := by
  intro l hl
  change l.val ≤ bound 7 at hl
  norm_num [bound] at hl
  change SelectedAt 1012 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyPositivityLinks_2_c : EndpointBound ⟨1015,0,8⟩ := by
  intro l hl
  change l.val ≤ bound 8 at hl
  norm_num [bound] at hl
  change SelectedAt 1015 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyPositivityLinks_3_p : EndpointBound ⟨1014,0,9⟩ := by
  intro l hl
  change l.val ≤ bound 9 at hl
  norm_num [bound] at hl
  change SelectedAt 1014 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyPositivityLinks_3_c : EndpointBound ⟨1015,0,6⟩ := by
  intro l hl
  change l.val ≤ bound 6 at hl
  norm_num [bound] at hl
  change SelectedAt 1015 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyPositivityLinks_covered : ∀ link ∈ R0P.copyPositivityLinks, LinkBound link := by
  simp only [R0P.copyPositivityLinks,List.forall_mem_cons,List.forall_mem_nil,and_true,List.forall_mem_singleton]
  dsimp only [R0P.copyPositivityLink0,R0P.copyPositivityLink1,R0P.copyPositivityLink2,R0P.copyPositivityLink3]
  exact ⟨⟨copyPositivityLinks_0_p,copyPositivityLinks_0_c⟩,⟨⟨copyPositivityLinks_1_p,copyPositivityLinks_1_c⟩,⟨⟨copyPositivityLinks_2_p,copyPositivityLinks_2_c⟩,⟨⟨copyPositivityLinks_3_p,copyPositivityLinks_3_c⟩,by simp⟩⟩⟩⟩

theorem copyLinksAfterPositivity_0_p : EndpointBound ⟨64,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 64 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_0_c : EndpointBound ⟨1017,0,11⟩ := by
  intro l hl
  change l.val ≤ bound 11 at hl
  norm_num [bound] at hl
  change SelectedAt 1017 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_1_p : EndpointBound ⟨913,0,6⟩ := by
  intro l hl
  change l.val ≤ bound 6 at hl
  norm_num [bound] at hl
  change SelectedAt 913 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_1_c : EndpointBound ⟨1017,0,7⟩ := by
  intro l hl
  change l.val ≤ bound 7 at hl
  norm_num [bound] at hl
  change SelectedAt 1017 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_2_p : EndpointBound ⟨523,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 523 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_2_c : EndpointBound ⟨1018,0,11⟩ := by
  intro l hl
  change l.val ≤ bound 11 at hl
  norm_num [bound] at hl
  change SelectedAt 1018 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_3_p : EndpointBound ⟨475,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 475 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_3_c : EndpointBound ⟨540,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 540 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_4_p : EndpointBound ⟨523,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 523 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_4_c : EndpointBound ⟨540,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 540 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_5_p : EndpointBound ⟨1018,0,11⟩ := by
  intro l hl
  change l.val ≤ bound 11 at hl
  norm_num [bound] at hl
  change SelectedAt 1018 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_5_c : EndpointBound ⟨528,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 528 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_6_p : EndpointBound ⟨539,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 539 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_6_c : EndpointBound ⟨556,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 556 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_7_p : EndpointBound ⟨539,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 539 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_7_c : EndpointBound ⟨544,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 544 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_8_p : EndpointBound ⟨555,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 555 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_8_c : EndpointBound ⟨572,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 572 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_9_p : EndpointBound ⟨555,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 555 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_9_c : EndpointBound ⟨560,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 560 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_10_p : EndpointBound ⟨571,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 571 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_10_c : EndpointBound ⟨588,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 588 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_11_p : EndpointBound ⟨571,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 571 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_11_c : EndpointBound ⟨576,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 576 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_12_p : EndpointBound ⟨587,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 587 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_12_c : EndpointBound ⟨604,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 604 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_13_p : EndpointBound ⟨587,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 587 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_13_c : EndpointBound ⟨592,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 592 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_14_p : EndpointBound ⟨603,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 603 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_14_c : EndpointBound ⟨620,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 620 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_15_p : EndpointBound ⟨603,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 603 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_15_c : EndpointBound ⟨608,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 608 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_16_p : EndpointBound ⟨619,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 619 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_16_c : EndpointBound ⟨636,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 636 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_17_p : EndpointBound ⟨619,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 619 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_17_c : EndpointBound ⟨624,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 624 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_18_p : EndpointBound ⟨635,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 635 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_18_c : EndpointBound ⟨652,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 652 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_19_p : EndpointBound ⟨635,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 635 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_19_c : EndpointBound ⟨640,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 640 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_20_p : EndpointBound ⟨651,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 651 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_20_c : EndpointBound ⟨668,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 668 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_21_p : EndpointBound ⟨651,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 651 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_21_c : EndpointBound ⟨656,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 656 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_22_p : EndpointBound ⟨667,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 667 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_22_c : EndpointBound ⟨684,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 684 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_23_p : EndpointBound ⟨667,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 667 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_23_c : EndpointBound ⟨672,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 672 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_24_p : EndpointBound ⟨683,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 683 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_24_c : EndpointBound ⟨700,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 700 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_25_p : EndpointBound ⟨683,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 683 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_25_c : EndpointBound ⟨688,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 688 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_26_p : EndpointBound ⟨699,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 699 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_26_c : EndpointBound ⟨716,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 716 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_27_p : EndpointBound ⟨699,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 699 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_27_c : EndpointBound ⟨704,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 704 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_28_p : EndpointBound ⟨715,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 715 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_28_c : EndpointBound ⟨732,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 732 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_29_p : EndpointBound ⟨715,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 715 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_29_c : EndpointBound ⟨720,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 720 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_30_p : EndpointBound ⟨731,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 731 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_30_c : EndpointBound ⟨748,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 748 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_31_p : EndpointBound ⟨731,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 731 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_31_c : EndpointBound ⟨736,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 736 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_32_p : EndpointBound ⟨747,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 747 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_32_c : EndpointBound ⟨764,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 764 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_33_p : EndpointBound ⟨747,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 747 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_33_c : EndpointBound ⟨752,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 752 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_34_p : EndpointBound ⟨763,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 763 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_34_c : EndpointBound ⟨780,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 780 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_35_p : EndpointBound ⟨763,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 763 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_35_c : EndpointBound ⟨768,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 768 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_36_p : EndpointBound ⟨779,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 779 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_36_c : EndpointBound ⟨796,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 796 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_37_p : EndpointBound ⟨779,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 779 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_37_c : EndpointBound ⟨784,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 784 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_38_p : EndpointBound ⟨795,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 795 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_38_c : EndpointBound ⟨812,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 812 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_39_p : EndpointBound ⟨795,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 795 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_39_c : EndpointBound ⟨800,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 800 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_40_p : EndpointBound ⟨811,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 811 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_40_c : EndpointBound ⟨828,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 828 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_41_p : EndpointBound ⟨811,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 811 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_41_c : EndpointBound ⟨816,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 816 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_42_p : EndpointBound ⟨827,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 827 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_42_c : EndpointBound ⟨844,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 844 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_43_p : EndpointBound ⟨827,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 827 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_43_c : EndpointBound ⟨832,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 832 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_44_p : EndpointBound ⟨843,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 843 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_44_c : EndpointBound ⟨860,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 860 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_45_p : EndpointBound ⟨843,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 843 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_45_c : EndpointBound ⟨848,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 848 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_46_p : EndpointBound ⟨59,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 59 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_46_c : EndpointBound ⟨913,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 913 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_47_p : EndpointBound ⟨914,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 914 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_47_c : EndpointBound ⟨76,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 76 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_48_p : EndpointBound ⟨914,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 914 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_48_c : EndpointBound ⟨64,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 64 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_49_p : EndpointBound ⟨75,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 75 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_49_c : EndpointBound ⟨917,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 917 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_50_p : EndpointBound ⟨918,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 918 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_50_c : EndpointBound ⟨92,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 92 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_51_p : EndpointBound ⟨918,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 918 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_51_c : EndpointBound ⟨80,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 80 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_52_p : EndpointBound ⟨91,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 91 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_52_c : EndpointBound ⟨921,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 921 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_53_p : EndpointBound ⟨922,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 922 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_53_c : EndpointBound ⟨108,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 108 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_54_p : EndpointBound ⟨922,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 922 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_54_c : EndpointBound ⟨96,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 96 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_55_p : EndpointBound ⟨107,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 107 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_55_c : EndpointBound ⟨925,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 925 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_56_p : EndpointBound ⟨926,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 926 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_56_c : EndpointBound ⟨124,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 124 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_57_p : EndpointBound ⟨926,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 926 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_57_c : EndpointBound ⟨112,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 112 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_58_p : EndpointBound ⟨123,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 123 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_58_c : EndpointBound ⟨929,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 929 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_59_p : EndpointBound ⟨930,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 930 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_59_c : EndpointBound ⟨140,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 140 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_60_p : EndpointBound ⟨930,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 930 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_60_c : EndpointBound ⟨128,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 128 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_61_p : EndpointBound ⟨139,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 139 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_61_c : EndpointBound ⟨933,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 933 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_62_p : EndpointBound ⟨934,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 934 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_62_c : EndpointBound ⟨156,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 156 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_63_p : EndpointBound ⟨934,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 934 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_63_c : EndpointBound ⟨144,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 144 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_64_p : EndpointBound ⟨155,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 155 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_64_c : EndpointBound ⟨937,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 937 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_65_p : EndpointBound ⟨938,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 938 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_65_c : EndpointBound ⟨172,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 172 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_66_p : EndpointBound ⟨938,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 938 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_66_c : EndpointBound ⟨160,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 160 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_67_p : EndpointBound ⟨171,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 171 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_67_c : EndpointBound ⟨941,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 941 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_68_p : EndpointBound ⟨942,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 942 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_68_c : EndpointBound ⟨188,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 188 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_69_p : EndpointBound ⟨942,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 942 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_69_c : EndpointBound ⟨176,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 176 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_70_p : EndpointBound ⟨187,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 187 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_70_c : EndpointBound ⟨945,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 945 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_71_p : EndpointBound ⟨946,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 946 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_71_c : EndpointBound ⟨204,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 204 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_72_p : EndpointBound ⟨946,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 946 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_72_c : EndpointBound ⟨192,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 192 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_73_p : EndpointBound ⟨203,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 203 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_73_c : EndpointBound ⟨949,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 949 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_74_p : EndpointBound ⟨950,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 950 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_74_c : EndpointBound ⟨220,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 220 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_75_p : EndpointBound ⟨950,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 950 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_75_c : EndpointBound ⟨208,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 208 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_76_p : EndpointBound ⟨219,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 219 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_76_c : EndpointBound ⟨953,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 953 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_77_p : EndpointBound ⟨954,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 954 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_77_c : EndpointBound ⟨236,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 236 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_78_p : EndpointBound ⟨954,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 954 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_78_c : EndpointBound ⟨224,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 224 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_79_p : EndpointBound ⟨235,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 235 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_79_c : EndpointBound ⟨957,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 957 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_80_p : EndpointBound ⟨958,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 958 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_80_c : EndpointBound ⟨252,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 252 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_81_p : EndpointBound ⟨958,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 958 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_81_c : EndpointBound ⟨240,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 240 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_82_p : EndpointBound ⟨251,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 251 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_82_c : EndpointBound ⟨961,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 961 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_83_p : EndpointBound ⟨962,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 962 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_83_c : EndpointBound ⟨268,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 268 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_84_p : EndpointBound ⟨962,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 962 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_84_c : EndpointBound ⟨256,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 256 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_85_p : EndpointBound ⟨267,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 267 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_85_c : EndpointBound ⟨965,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 965 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_86_p : EndpointBound ⟨966,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 966 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_86_c : EndpointBound ⟨284,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 284 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_87_p : EndpointBound ⟨966,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 966 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_87_c : EndpointBound ⟨272,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 272 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_88_p : EndpointBound ⟨283,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 283 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_88_c : EndpointBound ⟨969,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 969 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_89_p : EndpointBound ⟨970,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 970 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_89_c : EndpointBound ⟨300,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 300 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_90_p : EndpointBound ⟨970,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 970 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_90_c : EndpointBound ⟨288,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 288 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_91_p : EndpointBound ⟨299,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 299 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_91_c : EndpointBound ⟨973,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 973 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_92_p : EndpointBound ⟨974,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 974 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_92_c : EndpointBound ⟨316,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 316 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_93_p : EndpointBound ⟨974,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 974 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_93_c : EndpointBound ⟨304,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 304 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_94_p : EndpointBound ⟨315,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 315 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_94_c : EndpointBound ⟨977,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 977 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_95_p : EndpointBound ⟨978,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 978 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_95_c : EndpointBound ⟨332,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 332 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_96_p : EndpointBound ⟨978,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 978 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_96_c : EndpointBound ⟨320,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 320 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_97_p : EndpointBound ⟨331,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 331 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_97_c : EndpointBound ⟨981,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 981 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_98_p : EndpointBound ⟨982,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 982 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_98_c : EndpointBound ⟨348,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 348 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_99_p : EndpointBound ⟨982,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 982 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_99_c : EndpointBound ⟨336,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 336 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_100_p : EndpointBound ⟨347,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 347 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_100_c : EndpointBound ⟨985,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 985 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_101_p : EndpointBound ⟨986,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 986 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_101_c : EndpointBound ⟨364,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 364 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_102_p : EndpointBound ⟨986,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 986 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_102_c : EndpointBound ⟨352,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 352 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_103_p : EndpointBound ⟨363,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 363 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_103_c : EndpointBound ⟨989,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 989 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_104_p : EndpointBound ⟨990,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 990 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_104_c : EndpointBound ⟨380,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 380 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_105_p : EndpointBound ⟨990,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 990 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_105_c : EndpointBound ⟨368,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 368 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_106_p : EndpointBound ⟨379,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 379 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_106_c : EndpointBound ⟨993,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 993 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_107_p : EndpointBound ⟨994,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 994 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_107_c : EndpointBound ⟨396,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 396 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_108_p : EndpointBound ⟨994,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 994 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_108_c : EndpointBound ⟨384,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 384 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_109_p : EndpointBound ⟨395,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 395 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_109_c : EndpointBound ⟨997,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 997 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_110_p : EndpointBound ⟨998,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 998 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_110_c : EndpointBound ⟨876,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 876 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_111_p : EndpointBound ⟨998,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 998 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_111_c : EndpointBound ⟨864,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 864 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_112_p : EndpointBound ⟨875,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 875 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_112_c : EndpointBound ⟨1001,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 1001 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_113_p : EndpointBound ⟨1002,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 1002 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_113_c : EndpointBound ⟨892,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 892 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_114_p : EndpointBound ⟨1002,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 1002 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_114_c : EndpointBound ⟨880,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 880 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_115_p : EndpointBound ⟨891,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 891 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_115_c : EndpointBound ⟨1005,0,12⟩ := by
  intro l hl
  change l.val ≤ bound 12 at hl
  norm_num [bound] at hl
  change SelectedAt 1005 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_116_p : EndpointBound ⟨1006,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 1006 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_116_c : EndpointBound ⟨908,0,1⟩ := by
  intro l hl
  change l.val ≤ bound 1 at hl
  norm_num [bound] at hl
  change SelectedAt 908 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_117_p : EndpointBound ⟨1006,0,13⟩ := by
  intro l hl
  change l.val ≤ bound 13 at hl
  norm_num [bound] at hl
  change SelectedAt 1006 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_117_c : EndpointBound ⟨896,0,10⟩ := by
  intro l hl
  change l.val ≤ bound 10 at hl
  norm_num [bound] at hl
  change SelectedAt 896 0 l.val
  norm_num [SelectedAt] <;> omega

theorem copyLinksAfterPositivity_covered : ∀ link ∈ R0P.copyLinksAfterPositivity, LinkBound link := by
  simp only [R0P.copyLinksAfterPositivity,List.forall_mem_cons,List.forall_mem_nil,and_true,List.forall_mem_singleton]
  exact ⟨⟨copyLinksAfterPositivity_0_p,copyLinksAfterPositivity_0_c⟩,⟨⟨copyLinksAfterPositivity_1_p,copyLinksAfterPositivity_1_c⟩,⟨⟨copyLinksAfterPositivity_2_p,copyLinksAfterPositivity_2_c⟩,⟨⟨copyLinksAfterPositivity_3_p,copyLinksAfterPositivity_3_c⟩,⟨⟨copyLinksAfterPositivity_4_p,copyLinksAfterPositivity_4_c⟩,⟨⟨copyLinksAfterPositivity_5_p,copyLinksAfterPositivity_5_c⟩,⟨⟨copyLinksAfterPositivity_6_p,copyLinksAfterPositivity_6_c⟩,⟨⟨copyLinksAfterPositivity_7_p,copyLinksAfterPositivity_7_c⟩,⟨⟨copyLinksAfterPositivity_8_p,copyLinksAfterPositivity_8_c⟩,⟨⟨copyLinksAfterPositivity_9_p,copyLinksAfterPositivity_9_c⟩,⟨⟨copyLinksAfterPositivity_10_p,copyLinksAfterPositivity_10_c⟩,⟨⟨copyLinksAfterPositivity_11_p,copyLinksAfterPositivity_11_c⟩,⟨⟨copyLinksAfterPositivity_12_p,copyLinksAfterPositivity_12_c⟩,⟨⟨copyLinksAfterPositivity_13_p,copyLinksAfterPositivity_13_c⟩,⟨⟨copyLinksAfterPositivity_14_p,copyLinksAfterPositivity_14_c⟩,⟨⟨copyLinksAfterPositivity_15_p,copyLinksAfterPositivity_15_c⟩,⟨⟨copyLinksAfterPositivity_16_p,copyLinksAfterPositivity_16_c⟩,⟨⟨copyLinksAfterPositivity_17_p,copyLinksAfterPositivity_17_c⟩,⟨⟨copyLinksAfterPositivity_18_p,copyLinksAfterPositivity_18_c⟩,⟨⟨copyLinksAfterPositivity_19_p,copyLinksAfterPositivity_19_c⟩,⟨⟨copyLinksAfterPositivity_20_p,copyLinksAfterPositivity_20_c⟩,⟨⟨copyLinksAfterPositivity_21_p,copyLinksAfterPositivity_21_c⟩,⟨⟨copyLinksAfterPositivity_22_p,copyLinksAfterPositivity_22_c⟩,⟨⟨copyLinksAfterPositivity_23_p,copyLinksAfterPositivity_23_c⟩,⟨⟨copyLinksAfterPositivity_24_p,copyLinksAfterPositivity_24_c⟩,⟨⟨copyLinksAfterPositivity_25_p,copyLinksAfterPositivity_25_c⟩,⟨⟨copyLinksAfterPositivity_26_p,copyLinksAfterPositivity_26_c⟩,⟨⟨copyLinksAfterPositivity_27_p,copyLinksAfterPositivity_27_c⟩,⟨⟨copyLinksAfterPositivity_28_p,copyLinksAfterPositivity_28_c⟩,⟨⟨copyLinksAfterPositivity_29_p,copyLinksAfterPositivity_29_c⟩,⟨⟨copyLinksAfterPositivity_30_p,copyLinksAfterPositivity_30_c⟩,⟨⟨copyLinksAfterPositivity_31_p,copyLinksAfterPositivity_31_c⟩,⟨⟨copyLinksAfterPositivity_32_p,copyLinksAfterPositivity_32_c⟩,⟨⟨copyLinksAfterPositivity_33_p,copyLinksAfterPositivity_33_c⟩,⟨⟨copyLinksAfterPositivity_34_p,copyLinksAfterPositivity_34_c⟩,⟨⟨copyLinksAfterPositivity_35_p,copyLinksAfterPositivity_35_c⟩,⟨⟨copyLinksAfterPositivity_36_p,copyLinksAfterPositivity_36_c⟩,⟨⟨copyLinksAfterPositivity_37_p,copyLinksAfterPositivity_37_c⟩,⟨⟨copyLinksAfterPositivity_38_p,copyLinksAfterPositivity_38_c⟩,⟨⟨copyLinksAfterPositivity_39_p,copyLinksAfterPositivity_39_c⟩,⟨⟨copyLinksAfterPositivity_40_p,copyLinksAfterPositivity_40_c⟩,⟨⟨copyLinksAfterPositivity_41_p,copyLinksAfterPositivity_41_c⟩,⟨⟨copyLinksAfterPositivity_42_p,copyLinksAfterPositivity_42_c⟩,⟨⟨copyLinksAfterPositivity_43_p,copyLinksAfterPositivity_43_c⟩,⟨⟨copyLinksAfterPositivity_44_p,copyLinksAfterPositivity_44_c⟩,⟨⟨copyLinksAfterPositivity_45_p,copyLinksAfterPositivity_45_c⟩,⟨⟨copyLinksAfterPositivity_46_p,copyLinksAfterPositivity_46_c⟩,⟨⟨copyLinksAfterPositivity_47_p,copyLinksAfterPositivity_47_c⟩,⟨⟨copyLinksAfterPositivity_48_p,copyLinksAfterPositivity_48_c⟩,⟨⟨copyLinksAfterPositivity_49_p,copyLinksAfterPositivity_49_c⟩,⟨⟨copyLinksAfterPositivity_50_p,copyLinksAfterPositivity_50_c⟩,⟨⟨copyLinksAfterPositivity_51_p,copyLinksAfterPositivity_51_c⟩,⟨⟨copyLinksAfterPositivity_52_p,copyLinksAfterPositivity_52_c⟩,⟨⟨copyLinksAfterPositivity_53_p,copyLinksAfterPositivity_53_c⟩,⟨⟨copyLinksAfterPositivity_54_p,copyLinksAfterPositivity_54_c⟩,⟨⟨copyLinksAfterPositivity_55_p,copyLinksAfterPositivity_55_c⟩,⟨⟨copyLinksAfterPositivity_56_p,copyLinksAfterPositivity_56_c⟩,⟨⟨copyLinksAfterPositivity_57_p,copyLinksAfterPositivity_57_c⟩,⟨⟨copyLinksAfterPositivity_58_p,copyLinksAfterPositivity_58_c⟩,⟨⟨copyLinksAfterPositivity_59_p,copyLinksAfterPositivity_59_c⟩,⟨⟨copyLinksAfterPositivity_60_p,copyLinksAfterPositivity_60_c⟩,⟨⟨copyLinksAfterPositivity_61_p,copyLinksAfterPositivity_61_c⟩,⟨⟨copyLinksAfterPositivity_62_p,copyLinksAfterPositivity_62_c⟩,⟨⟨copyLinksAfterPositivity_63_p,copyLinksAfterPositivity_63_c⟩,⟨⟨copyLinksAfterPositivity_64_p,copyLinksAfterPositivity_64_c⟩,⟨⟨copyLinksAfterPositivity_65_p,copyLinksAfterPositivity_65_c⟩,⟨⟨copyLinksAfterPositivity_66_p,copyLinksAfterPositivity_66_c⟩,⟨⟨copyLinksAfterPositivity_67_p,copyLinksAfterPositivity_67_c⟩,⟨⟨copyLinksAfterPositivity_68_p,copyLinksAfterPositivity_68_c⟩,⟨⟨copyLinksAfterPositivity_69_p,copyLinksAfterPositivity_69_c⟩,⟨⟨copyLinksAfterPositivity_70_p,copyLinksAfterPositivity_70_c⟩,⟨⟨copyLinksAfterPositivity_71_p,copyLinksAfterPositivity_71_c⟩,⟨⟨copyLinksAfterPositivity_72_p,copyLinksAfterPositivity_72_c⟩,⟨⟨copyLinksAfterPositivity_73_p,copyLinksAfterPositivity_73_c⟩,⟨⟨copyLinksAfterPositivity_74_p,copyLinksAfterPositivity_74_c⟩,⟨⟨copyLinksAfterPositivity_75_p,copyLinksAfterPositivity_75_c⟩,⟨⟨copyLinksAfterPositivity_76_p,copyLinksAfterPositivity_76_c⟩,⟨⟨copyLinksAfterPositivity_77_p,copyLinksAfterPositivity_77_c⟩,⟨⟨copyLinksAfterPositivity_78_p,copyLinksAfterPositivity_78_c⟩,⟨⟨copyLinksAfterPositivity_79_p,copyLinksAfterPositivity_79_c⟩,⟨⟨copyLinksAfterPositivity_80_p,copyLinksAfterPositivity_80_c⟩,⟨⟨copyLinksAfterPositivity_81_p,copyLinksAfterPositivity_81_c⟩,⟨⟨copyLinksAfterPositivity_82_p,copyLinksAfterPositivity_82_c⟩,⟨⟨copyLinksAfterPositivity_83_p,copyLinksAfterPositivity_83_c⟩,⟨⟨copyLinksAfterPositivity_84_p,copyLinksAfterPositivity_84_c⟩,⟨⟨copyLinksAfterPositivity_85_p,copyLinksAfterPositivity_85_c⟩,⟨⟨copyLinksAfterPositivity_86_p,copyLinksAfterPositivity_86_c⟩,⟨⟨copyLinksAfterPositivity_87_p,copyLinksAfterPositivity_87_c⟩,⟨⟨copyLinksAfterPositivity_88_p,copyLinksAfterPositivity_88_c⟩,⟨⟨copyLinksAfterPositivity_89_p,copyLinksAfterPositivity_89_c⟩,⟨⟨copyLinksAfterPositivity_90_p,copyLinksAfterPositivity_90_c⟩,⟨⟨copyLinksAfterPositivity_91_p,copyLinksAfterPositivity_91_c⟩,⟨⟨copyLinksAfterPositivity_92_p,copyLinksAfterPositivity_92_c⟩,⟨⟨copyLinksAfterPositivity_93_p,copyLinksAfterPositivity_93_c⟩,⟨⟨copyLinksAfterPositivity_94_p,copyLinksAfterPositivity_94_c⟩,⟨⟨copyLinksAfterPositivity_95_p,copyLinksAfterPositivity_95_c⟩,⟨⟨copyLinksAfterPositivity_96_p,copyLinksAfterPositivity_96_c⟩,⟨⟨copyLinksAfterPositivity_97_p,copyLinksAfterPositivity_97_c⟩,⟨⟨copyLinksAfterPositivity_98_p,copyLinksAfterPositivity_98_c⟩,⟨⟨copyLinksAfterPositivity_99_p,copyLinksAfterPositivity_99_c⟩,⟨⟨copyLinksAfterPositivity_100_p,copyLinksAfterPositivity_100_c⟩,⟨⟨copyLinksAfterPositivity_101_p,copyLinksAfterPositivity_101_c⟩,⟨⟨copyLinksAfterPositivity_102_p,copyLinksAfterPositivity_102_c⟩,⟨⟨copyLinksAfterPositivity_103_p,copyLinksAfterPositivity_103_c⟩,⟨⟨copyLinksAfterPositivity_104_p,copyLinksAfterPositivity_104_c⟩,⟨⟨copyLinksAfterPositivity_105_p,copyLinksAfterPositivity_105_c⟩,⟨⟨copyLinksAfterPositivity_106_p,copyLinksAfterPositivity_106_c⟩,⟨⟨copyLinksAfterPositivity_107_p,copyLinksAfterPositivity_107_c⟩,⟨⟨copyLinksAfterPositivity_108_p,copyLinksAfterPositivity_108_c⟩,⟨⟨copyLinksAfterPositivity_109_p,copyLinksAfterPositivity_109_c⟩,⟨⟨copyLinksAfterPositivity_110_p,copyLinksAfterPositivity_110_c⟩,⟨⟨copyLinksAfterPositivity_111_p,copyLinksAfterPositivity_111_c⟩,⟨⟨copyLinksAfterPositivity_112_p,copyLinksAfterPositivity_112_c⟩,⟨⟨copyLinksAfterPositivity_113_p,copyLinksAfterPositivity_113_c⟩,⟨⟨copyLinksAfterPositivity_114_p,copyLinksAfterPositivity_114_c⟩,⟨⟨copyLinksAfterPositivity_115_p,copyLinksAfterPositivity_115_c⟩,⟨⟨copyLinksAfterPositivity_116_p,copyLinksAfterPositivity_116_c⟩,⟨⟨copyLinksAfterPositivity_117_p,copyLinksAfterPositivity_117_c⟩,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem registry_covered : ∀ link ∈ R0P.copyLinks, LinkBound link := by
  intro link hl
  change link ∈ (R0P.copyLinksBeforePositivity ++ R0P.copyPositivityLinks) ++ R0P.copyLinksAfterPositivity at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact copyLinksBeforePositivity_covered link hl
    · exact copyPositivityLinks_covered link hl
  · exact copyLinksAfterPositivity_covered link hl

#print axioms pattern0_bound
#print axioms pattern1_bound
#print axioms pattern2_bound
#print axioms pattern3_bound
#print axioms pattern4_bound
#print axioms pattern5_bound
#print axioms pattern6_bound
#print axioms pattern7_bound
#print axioms pattern8_bound
#print axioms pattern9_bound
#print axioms pattern10_bound
#print axioms pattern11_bound
#print axioms pattern12_bound
#print axioms pattern13_bound
#print axioms pattern_bound
#print axioms copyLinksBeforePositivity_0_p
#print axioms copyLinksBeforePositivity_0_c
#print axioms copyLinksBeforePositivity_1_p
#print axioms copyLinksBeforePositivity_1_c
#print axioms copyLinksBeforePositivity_2_p
#print axioms copyLinksBeforePositivity_2_c
#print axioms copyLinksBeforePositivity_3_p
#print axioms copyLinksBeforePositivity_3_c
#print axioms copyLinksBeforePositivity_4_p
#print axioms copyLinksBeforePositivity_4_c
#print axioms copyLinksBeforePositivity_5_p
#print axioms copyLinksBeforePositivity_5_c
#print axioms copyLinksBeforePositivity_6_p
#print axioms copyLinksBeforePositivity_6_c
#print axioms copyLinksBeforePositivity_7_p
#print axioms copyLinksBeforePositivity_7_c
#print axioms copyLinksBeforePositivity_8_p
#print axioms copyLinksBeforePositivity_8_c
#print axioms copyLinksBeforePositivity_9_p
#print axioms copyLinksBeforePositivity_9_c
#print axioms copyLinksBeforePositivity_10_p
#print axioms copyLinksBeforePositivity_10_c
#print axioms copyLinksBeforePositivity_11_p
#print axioms copyLinksBeforePositivity_11_c
#print axioms copyLinksBeforePositivity_12_p
#print axioms copyLinksBeforePositivity_12_c
#print axioms copyLinksBeforePositivity_13_p
#print axioms copyLinksBeforePositivity_13_c
#print axioms copyLinksBeforePositivity_covered
#print axioms copyPositivityLinks_0_p
#print axioms copyPositivityLinks_0_c
#print axioms copyPositivityLinks_1_p
#print axioms copyPositivityLinks_1_c
#print axioms copyPositivityLinks_2_p
#print axioms copyPositivityLinks_2_c
#print axioms copyPositivityLinks_3_p
#print axioms copyPositivityLinks_3_c
#print axioms copyPositivityLinks_covered
#print axioms copyLinksAfterPositivity_0_p
#print axioms copyLinksAfterPositivity_0_c
#print axioms copyLinksAfterPositivity_1_p
#print axioms copyLinksAfterPositivity_1_c
#print axioms copyLinksAfterPositivity_2_p
#print axioms copyLinksAfterPositivity_2_c
#print axioms copyLinksAfterPositivity_3_p
#print axioms copyLinksAfterPositivity_3_c
#print axioms copyLinksAfterPositivity_4_p
#print axioms copyLinksAfterPositivity_4_c
#print axioms copyLinksAfterPositivity_5_p
#print axioms copyLinksAfterPositivity_5_c
#print axioms copyLinksAfterPositivity_6_p
#print axioms copyLinksAfterPositivity_6_c
#print axioms copyLinksAfterPositivity_7_p
#print axioms copyLinksAfterPositivity_7_c
#print axioms copyLinksAfterPositivity_8_p
#print axioms copyLinksAfterPositivity_8_c
#print axioms copyLinksAfterPositivity_9_p
#print axioms copyLinksAfterPositivity_9_c
#print axioms copyLinksAfterPositivity_10_p
#print axioms copyLinksAfterPositivity_10_c
#print axioms copyLinksAfterPositivity_11_p
#print axioms copyLinksAfterPositivity_11_c
#print axioms copyLinksAfterPositivity_12_p
#print axioms copyLinksAfterPositivity_12_c
#print axioms copyLinksAfterPositivity_13_p
#print axioms copyLinksAfterPositivity_13_c
#print axioms copyLinksAfterPositivity_14_p
#print axioms copyLinksAfterPositivity_14_c
#print axioms copyLinksAfterPositivity_15_p
#print axioms copyLinksAfterPositivity_15_c
#print axioms copyLinksAfterPositivity_16_p
#print axioms copyLinksAfterPositivity_16_c
#print axioms copyLinksAfterPositivity_17_p
#print axioms copyLinksAfterPositivity_17_c
#print axioms copyLinksAfterPositivity_18_p
#print axioms copyLinksAfterPositivity_18_c
#print axioms copyLinksAfterPositivity_19_p
#print axioms copyLinksAfterPositivity_19_c
#print axioms copyLinksAfterPositivity_20_p
#print axioms copyLinksAfterPositivity_20_c
#print axioms copyLinksAfterPositivity_21_p
#print axioms copyLinksAfterPositivity_21_c
#print axioms copyLinksAfterPositivity_22_p
#print axioms copyLinksAfterPositivity_22_c
#print axioms copyLinksAfterPositivity_23_p
#print axioms copyLinksAfterPositivity_23_c
#print axioms copyLinksAfterPositivity_24_p
#print axioms copyLinksAfterPositivity_24_c
#print axioms copyLinksAfterPositivity_25_p
#print axioms copyLinksAfterPositivity_25_c
#print axioms copyLinksAfterPositivity_26_p
#print axioms copyLinksAfterPositivity_26_c
#print axioms copyLinksAfterPositivity_27_p
#print axioms copyLinksAfterPositivity_27_c
#print axioms copyLinksAfterPositivity_28_p
#print axioms copyLinksAfterPositivity_28_c
#print axioms copyLinksAfterPositivity_29_p
#print axioms copyLinksAfterPositivity_29_c
#print axioms copyLinksAfterPositivity_30_p
#print axioms copyLinksAfterPositivity_30_c
#print axioms copyLinksAfterPositivity_31_p
#print axioms copyLinksAfterPositivity_31_c
#print axioms copyLinksAfterPositivity_32_p
#print axioms copyLinksAfterPositivity_32_c
#print axioms copyLinksAfterPositivity_33_p
#print axioms copyLinksAfterPositivity_33_c
#print axioms copyLinksAfterPositivity_34_p
#print axioms copyLinksAfterPositivity_34_c
#print axioms copyLinksAfterPositivity_35_p
#print axioms copyLinksAfterPositivity_35_c
#print axioms copyLinksAfterPositivity_36_p
#print axioms copyLinksAfterPositivity_36_c
#print axioms copyLinksAfterPositivity_37_p
#print axioms copyLinksAfterPositivity_37_c
#print axioms copyLinksAfterPositivity_38_p
#print axioms copyLinksAfterPositivity_38_c
#print axioms copyLinksAfterPositivity_39_p
#print axioms copyLinksAfterPositivity_39_c
#print axioms copyLinksAfterPositivity_40_p
#print axioms copyLinksAfterPositivity_40_c
#print axioms copyLinksAfterPositivity_41_p
#print axioms copyLinksAfterPositivity_41_c
#print axioms copyLinksAfterPositivity_42_p
#print axioms copyLinksAfterPositivity_42_c
#print axioms copyLinksAfterPositivity_43_p
#print axioms copyLinksAfterPositivity_43_c
#print axioms copyLinksAfterPositivity_44_p
#print axioms copyLinksAfterPositivity_44_c
#print axioms copyLinksAfterPositivity_45_p
#print axioms copyLinksAfterPositivity_45_c
#print axioms copyLinksAfterPositivity_46_p
#print axioms copyLinksAfterPositivity_46_c
#print axioms copyLinksAfterPositivity_47_p
#print axioms copyLinksAfterPositivity_47_c
#print axioms copyLinksAfterPositivity_48_p
#print axioms copyLinksAfterPositivity_48_c
#print axioms copyLinksAfterPositivity_49_p
#print axioms copyLinksAfterPositivity_49_c
#print axioms copyLinksAfterPositivity_50_p
#print axioms copyLinksAfterPositivity_50_c
#print axioms copyLinksAfterPositivity_51_p
#print axioms copyLinksAfterPositivity_51_c
#print axioms copyLinksAfterPositivity_52_p
#print axioms copyLinksAfterPositivity_52_c
#print axioms copyLinksAfterPositivity_53_p
#print axioms copyLinksAfterPositivity_53_c
#print axioms copyLinksAfterPositivity_54_p
#print axioms copyLinksAfterPositivity_54_c
#print axioms copyLinksAfterPositivity_55_p
#print axioms copyLinksAfterPositivity_55_c
#print axioms copyLinksAfterPositivity_56_p
#print axioms copyLinksAfterPositivity_56_c
#print axioms copyLinksAfterPositivity_57_p
#print axioms copyLinksAfterPositivity_57_c
#print axioms copyLinksAfterPositivity_58_p
#print axioms copyLinksAfterPositivity_58_c
#print axioms copyLinksAfterPositivity_59_p
#print axioms copyLinksAfterPositivity_59_c
#print axioms copyLinksAfterPositivity_60_p
#print axioms copyLinksAfterPositivity_60_c
#print axioms copyLinksAfterPositivity_61_p
#print axioms copyLinksAfterPositivity_61_c
#print axioms copyLinksAfterPositivity_62_p
#print axioms copyLinksAfterPositivity_62_c
#print axioms copyLinksAfterPositivity_63_p
#print axioms copyLinksAfterPositivity_63_c
#print axioms copyLinksAfterPositivity_64_p
#print axioms copyLinksAfterPositivity_64_c
#print axioms copyLinksAfterPositivity_65_p
#print axioms copyLinksAfterPositivity_65_c
#print axioms copyLinksAfterPositivity_66_p
#print axioms copyLinksAfterPositivity_66_c
#print axioms copyLinksAfterPositivity_67_p
#print axioms copyLinksAfterPositivity_67_c
#print axioms copyLinksAfterPositivity_68_p
#print axioms copyLinksAfterPositivity_68_c
#print axioms copyLinksAfterPositivity_69_p
#print axioms copyLinksAfterPositivity_69_c
#print axioms copyLinksAfterPositivity_70_p
#print axioms copyLinksAfterPositivity_70_c
#print axioms copyLinksAfterPositivity_71_p
#print axioms copyLinksAfterPositivity_71_c
#print axioms copyLinksAfterPositivity_72_p
#print axioms copyLinksAfterPositivity_72_c
#print axioms copyLinksAfterPositivity_73_p
#print axioms copyLinksAfterPositivity_73_c
#print axioms copyLinksAfterPositivity_74_p
#print axioms copyLinksAfterPositivity_74_c
#print axioms copyLinksAfterPositivity_75_p
#print axioms copyLinksAfterPositivity_75_c
#print axioms copyLinksAfterPositivity_76_p
#print axioms copyLinksAfterPositivity_76_c
#print axioms copyLinksAfterPositivity_77_p
#print axioms copyLinksAfterPositivity_77_c
#print axioms copyLinksAfterPositivity_78_p
#print axioms copyLinksAfterPositivity_78_c
#print axioms copyLinksAfterPositivity_79_p
#print axioms copyLinksAfterPositivity_79_c
#print axioms copyLinksAfterPositivity_80_p
#print axioms copyLinksAfterPositivity_80_c
#print axioms copyLinksAfterPositivity_81_p
#print axioms copyLinksAfterPositivity_81_c
#print axioms copyLinksAfterPositivity_82_p
#print axioms copyLinksAfterPositivity_82_c
#print axioms copyLinksAfterPositivity_83_p
#print axioms copyLinksAfterPositivity_83_c
#print axioms copyLinksAfterPositivity_84_p
#print axioms copyLinksAfterPositivity_84_c
#print axioms copyLinksAfterPositivity_85_p
#print axioms copyLinksAfterPositivity_85_c
#print axioms copyLinksAfterPositivity_86_p
#print axioms copyLinksAfterPositivity_86_c
#print axioms copyLinksAfterPositivity_87_p
#print axioms copyLinksAfterPositivity_87_c
#print axioms copyLinksAfterPositivity_88_p
#print axioms copyLinksAfterPositivity_88_c
#print axioms copyLinksAfterPositivity_89_p
#print axioms copyLinksAfterPositivity_89_c
#print axioms copyLinksAfterPositivity_90_p
#print axioms copyLinksAfterPositivity_90_c
#print axioms copyLinksAfterPositivity_91_p
#print axioms copyLinksAfterPositivity_91_c
#print axioms copyLinksAfterPositivity_92_p
#print axioms copyLinksAfterPositivity_92_c
#print axioms copyLinksAfterPositivity_93_p
#print axioms copyLinksAfterPositivity_93_c
#print axioms copyLinksAfterPositivity_94_p
#print axioms copyLinksAfterPositivity_94_c
#print axioms copyLinksAfterPositivity_95_p
#print axioms copyLinksAfterPositivity_95_c
#print axioms copyLinksAfterPositivity_96_p
#print axioms copyLinksAfterPositivity_96_c
#print axioms copyLinksAfterPositivity_97_p
#print axioms copyLinksAfterPositivity_97_c
#print axioms copyLinksAfterPositivity_98_p
#print axioms copyLinksAfterPositivity_98_c
#print axioms copyLinksAfterPositivity_99_p
#print axioms copyLinksAfterPositivity_99_c
#print axioms copyLinksAfterPositivity_100_p
#print axioms copyLinksAfterPositivity_100_c
#print axioms copyLinksAfterPositivity_101_p
#print axioms copyLinksAfterPositivity_101_c
#print axioms copyLinksAfterPositivity_102_p
#print axioms copyLinksAfterPositivity_102_c
#print axioms copyLinksAfterPositivity_103_p
#print axioms copyLinksAfterPositivity_103_c
#print axioms copyLinksAfterPositivity_104_p
#print axioms copyLinksAfterPositivity_104_c
#print axioms copyLinksAfterPositivity_105_p
#print axioms copyLinksAfterPositivity_105_c
#print axioms copyLinksAfterPositivity_106_p
#print axioms copyLinksAfterPositivity_106_c
#print axioms copyLinksAfterPositivity_107_p
#print axioms copyLinksAfterPositivity_107_c
#print axioms copyLinksAfterPositivity_108_p
#print axioms copyLinksAfterPositivity_108_c
#print axioms copyLinksAfterPositivity_109_p
#print axioms copyLinksAfterPositivity_109_c
#print axioms copyLinksAfterPositivity_110_p
#print axioms copyLinksAfterPositivity_110_c
#print axioms copyLinksAfterPositivity_111_p
#print axioms copyLinksAfterPositivity_111_c
#print axioms copyLinksAfterPositivity_112_p
#print axioms copyLinksAfterPositivity_112_c
#print axioms copyLinksAfterPositivity_113_p
#print axioms copyLinksAfterPositivity_113_c
#print axioms copyLinksAfterPositivity_114_p
#print axioms copyLinksAfterPositivity_114_c
#print axioms copyLinksAfterPositivity_115_p
#print axioms copyLinksAfterPositivity_115_c
#print axioms copyLinksAfterPositivity_116_p
#print axioms copyLinksAfterPositivity_116_c
#print axioms copyLinksAfterPositivity_117_p
#print axioms copyLinksAfterPositivity_117_c
#print axioms copyLinksAfterPositivity_covered
#print axioms registry_covered
end PTOP.TraceCopyCoverageP
