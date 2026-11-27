import R0P.CopyConstants
import SatSparseCore

namespace PTOP.Satisfier.SparsePole
open PTOP.Satisfier.Sparse
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

def matchKey (ep : R0P.CopyLink → R0P.CopyEndpoint) (k : Fin 2) (l : R0P.CopyLink) : Bool :=
  decide (((ep l).row,(ep l).slot) = ((44 : Fin 1024),k))

theorem producer0_before :
    R0P.copyLinksBeforePositivity.filter (matchKey R0P.CopyLink.producer 0) = [⟨1124073481,0,0,⟨44,0,2⟩,⟨428,0,3⟩⟩] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_yes _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))))))))))))

theorem producer0_positive :
    R0P.copyPositivityLinks.filter (matchKey R0P.CopyLink.producer 0) = [] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))

theorem producer0_after :
    R0P.copyLinksAfterPositivity.filter (matchKey R0P.CopyLink.producer 0) = [] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem producer0 : R0P.copyLinks.filter (matchKey R0P.CopyLink.producer 0) = [⟨1124073481,0,0,⟨44,0,2⟩,⟨428,0,3⟩⟩] := by
  simp only [R0P.copyLinks, List.filter_append, producer0_before, producer0_positive, producer0_after, List.append_nil]

theorem producer1_before :
    R0P.copyLinksBeforePositivity.filter (matchKey R0P.CopyLink.producer 1) = [⟨1124073483,0,0,⟨44,1,6⟩,⟨1008,0,7⟩⟩] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_yes _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))))))))))))

theorem producer1_positive :
    R0P.copyPositivityLinks.filter (matchKey R0P.CopyLink.producer 1) = [] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))

theorem producer1_after :
    R0P.copyLinksAfterPositivity.filter (matchKey R0P.CopyLink.producer 1) = [] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem producer1 : R0P.copyLinks.filter (matchKey R0P.CopyLink.producer 1) = [⟨1124073483,0,0,⟨44,1,6⟩,⟨1008,0,7⟩⟩] := by
  simp only [R0P.copyLinks, List.filter_append, producer1_before, producer1_positive, producer1_after, List.append_nil]

theorem consumer0_before :
    R0P.copyLinksBeforePositivity.filter (matchKey R0P.CopyLink.consumer 0) = [] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))))))))))))

theorem consumer0_positive :
    R0P.copyPositivityLinks.filter (matchKey R0P.CopyLink.consumer 0) = [] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))

theorem consumer0_after :
    R0P.copyLinksAfterPositivity.filter (matchKey R0P.CopyLink.consumer 0) = [] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem consumer0 : R0P.copyLinks.filter (matchKey R0P.CopyLink.consumer 0) = [] := by
  simp only [R0P.copyLinks, List.filter_append, consumer0_before, consumer0_positive, consumer0_after, List.append_nil]

theorem consumer1_before :
    R0P.copyLinksBeforePositivity.filter (matchKey R0P.CopyLink.consumer 1) = [] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))))))))))))

theorem consumer1_positive :
    R0P.copyPositivityLinks.filter (matchKey R0P.CopyLink.consumer 1) = [] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))

theorem consumer1_after :
    R0P.copyLinksAfterPositivity.filter (matchKey R0P.CopyLink.consumer 1) = [] := by
  exact
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_no _ _ _ _ (by decide) (
    filter_nil _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem consumer1 : R0P.copyLinks.filter (matchKey R0P.CopyLink.consumer 1) = [] := by
  simp only [R0P.copyLinks, List.filter_append, consumer1_before, consumer1_positive, consumer1_after, List.append_nil]

#print axioms producer0
#print axioms producer1
#print axioms consumer0
#print axioms consumer1
end PTOP.Satisfier.SparsePole
