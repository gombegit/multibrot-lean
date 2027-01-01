/- Common original-plane terminal cells for actual normalized
forward accesses. The source and target compact flowers need
only be contained in their respective true original components.
The single original finite QC comparison maps those OPEN cells
exactly; no global transport of the compact filled sets is used. -/
module
public import GeneralMultibrot.ActualB13RelativeTerminalCoarseCells
public import GeneralMultibrot.ActualB13SelectedOriginalCoarseGraph
@[expose] public section
noncomputable section
open Set Topology Filter Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_paired_terminal_original_cells {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (A:TrackedReturn d hd a n)(B:TrackedReturn d hd b n)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb Q:ℂ≃ₜℂ)
    (hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    {ι κ:Type}[Finite ι][Finite κ]
    (Ma:TrueFiniteRelativeMarks A Ca ι)(Mb:TrueFiniteRelativeMarks B Cb κ)
    (hι:Nonempty ι)(hκ:Nonempty κ)
    (hPh:range Ma.phase=range Mb.phase)
    {R r sa sb:ℝ}(hR:0<R)(hr:R≤r)(hsa:0<sa)(hsb:0<sb)
    (hHigh:∀u:ℂ,‖u‖=1→∀t≥R,Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t)
    (hRay:∀u∈range Ma.phase,∀t:ℝ,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t)
    {x y:ℂ}(hx:x∈littleFill A.L)(hy:y∈littleFill B.L)
    (hxy:Q x=y)
    (hX:Ca.J x∈puzzleRegion hd Ca.a (range Ma.qa) sa)
    (hY:Cb.J y∈puzzleRegion hd Cb.a (range Mb.qa) sb)
    {Ka Kb P:Set ℂ}
    (hKa:Ka⊆filledJuliaSet d Ca.a)(hKb:Kb⊆filledJuliaSet d Cb.a)
    (hKaC:Ka⊆connectedComponentIn (puzzleRegion hd Ca.a (range Ma.qa) sa) (Ca.J x))
    (hKbC:Kb⊆connectedComponentIn (puzzleRegion hd Cb.a (range Mb.qa) sb) (Cb.J y))
    (hP:P⊆filledJuliaSet d Cb.a)
    (hSingle:connectedComponentIn (puzzleRegion hd Cb.a (range Mb.qa) sb) (Cb.J y)∩P⊆{Cb.J y}):
    ∃U V:Set ℂ, Ka⊆U∧Kb⊆Jb '' V∧IsOpen U∧IsOpen (Jb '' V)∧
      y∈V∧Nonempty (DiskCoordinates V y)∧
      (Jb∘Q∘Ja.symm) '' U=Jb '' V∧(Jb '' V)∩P⊆{Jb y}∧
      U⊆Ja '' {z|greenPotential d a z<r}∧V⊆{z|greenPotential d b z<r}:=by
  have hr0:0<r:=hR.trans_le hr
  let U₀:=connectedComponentIn (puzzleRegion hd a (range Ma.phase) r) x
  let V:=connectedComponentIn (puzzleRegion hd b (range Mb.phase) r) y
  have hSource:=actual_model_filled_terminal_in_transported_original_cell hd hn ha A Ca Ja hJa Ma hι
    hr0 hsa hx hX hKa hKaC
  have hTarget:=actual_model_filled_terminal_in_transported_original_cell hd hn hb B Cb Jb hJb Mb hκ
    hr0 hsb hy hY hKb hKbC
  obtain ⟨hxRegion,_⟩:=actual_true_relative_component_model_anchor hd hn ha A Ca Ma hι hr0 hsa hx hX
  obtain ⟨hyRegion,_⟩:=actual_true_relative_component_model_anchor hd hn hb B Cb Mb hκ hr0 hsb hy hY
  have hC:Q '' U₀=V:=by
    change Q '' connectedComponentIn (puzzleRegion hd a (range Ma.phase) r) x=_
    rw[actual_selected_coarse_component_image hd ha.1 hb.1 Q hRay hR hr hHigh hxRegion hxy,hPh]
  have hImg:(Jb∘Q∘Ja.symm) '' (Ja '' U₀)=Jb '' V:=by
    rw[←hC]
    ext z
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨Q u,⟨u,hu,rfl⟩,by simp⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨Ja u,⟨u,hu,rfl⟩,by simp⟩
  refine ⟨Ja '' U₀,V,hSource.1,hTarget.1,hSource.2.1,hTarget.2.1,
    mem_connectedComponentIn hyRegion,hTarget.2.2,hImg,
    actual_transported_original_cell_sole_model_marks hd hn hb B Cb Jb hJb Mb hκ hr0 hsb hy hY hP hSingle,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,(connectedComponentIn_subset _ _ hz).1,rfl⟩
  · intro z hz
    exact (connectedComponentIn_subset _ _ hz).1

end GeneralMultibrot.ActualNormalizedFilledEnd
