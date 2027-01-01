/- Genuine simultaneous old original coarse cells for the
normalized physical terminal paths. All actual model filled
points in one prescribed finite slit component lie in the
image of ONE original component. This follows from the true
finite dictionary, not by identifying two open domains or
asserting the original QC map transports little Julia sets. -/
module
public import GeneralMultibrot.ActualB13TrueFiniteRelativePuzzleTransfer
public import GeneralMultibrot.ActualB13TopologicalMarkedDiskClass
public import GeneralMultibrot.ActualPuzzleDomainMapping
public import GeneralMultibrot.ActualLittleFillProperties
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3100000

theorem actual_true_relative_component_model_anchor {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a:ℂ}(ha:a∈RepellingInfinite d)(T:TrackedReturn d hd a n)(Ca:ModelChart T)
    {ι:Type}[Finite ι](M:TrueFiniteRelativeMarks T Ca ι)(hX:Nonempty ι)
    {r s:ℝ}(hr:0<r)(hs:0<s){z:ℂ}(hz:z∈littleFill T.L)
    (hM:Ca.J z∈puzzleRegion hd Ca.a (range M.qa) s):
    z∈puzzleRegion hd a (range M.phase) r ∧
    (connectedComponentIn (puzzleRegion hd a (range M.phase) r) z ∩littleFill T.L)=
      {v∈littleFill T.L|Ca.J v∈connectedComponentIn
        (puzzleRegion hd Ca.a (range M.qa) s) (Ca.J z)}:=by
  have hK:littleFill T.L⊆filledJuliaSet d a:=fun v hv=>littleCycle_subset_filled hn _
    (mem_littleCycle.2 ⟨0,hn,v,hv,rfl⟩)
  have hAway:∀i,z≠M.za i:=by
    intro i he
    exact hM.2 ⟨M.qa i,mem_range_self i,Or.inr (he.symm ▸ M.qaLand i)⟩
  have hOrig:z∈puzzleRegion hd a (range M.phase) r:=by
    refine ⟨?_,?_⟩
    · change greenPotential d a z<r
      rw[greenPotential_zero_of_mem_filled hd (hK hz)]
      exact hr
    · rintro ⟨u,⟨i,rfl⟩,⟨t,ht,he⟩|hL⟩
      · have hT:=ray_green hd (globalChart d hd) ha.1 (M.unit i) ht
        rw[he,greenPotential_zero_of_mem_filled hd (hK hz)] at hT
        exact (ne_of_gt ht) hT.symm
      · exact hAway i (tendsto_nhds_unique hL (M.zaLand i))
  refine ⟨hOrig,?_⟩
  ext v
  constructor
  · rintro ⟨hv,hvK⟩
    have hvA:∀i,v≠M.za i:=by
      intro i he
      exact (connectedComponentIn_subset _ _ hv).2
        ⟨M.phase i,mem_range_self i,Or.inr (he.symm ▸ M.zaLand i)⟩
    exact ⟨hvK,(actual_true_finite_relative_slit_component hd hn ha T Ca M hX hr hs hz hvK hAway hvA).1 hv⟩
  · rintro ⟨hvK,hv⟩
    have hvA:∀i,v≠M.za i:=by
      intro i he
      exact (connectedComponentIn_subset _ _ hv).2
        ⟨M.qa i,mem_range_self i,Or.inr (he.symm ▸ M.qaLand i)⟩
    exact ⟨(actual_true_finite_relative_slit_component hd hn ha T Ca M hX hr hs hz hvK hAway hvA).2 hv,hvK⟩

theorem actual_model_filled_terminal_in_transported_original_cell {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a:ℂ}(ha:a∈RepellingInfinite d)(T:TrackedReturn d hd a n)(Ca:ModelChart T)
    (J:ℂ≃ₜℂ)(hJ:∀z,J z=Ca.J z)
    {ι:Type}[Finite ι](M:TrueFiniteRelativeMarks T Ca ι)(hX:Nonempty ι)
    {r s:ℝ}(hr:0<r)(hs:0<s){z:ℂ}(hz:z∈littleFill T.L)
    (hM:Ca.J z∈puzzleRegion hd Ca.a (range M.qa) s)
    {Q:Set ℂ}(hQ:Q⊆filledJuliaSet d Ca.a)
    (hQc:Q⊆connectedComponentIn (puzzleRegion hd Ca.a (range M.qa) s) (Ca.J z)):
    let U:=connectedComponentIn (puzzleRegion hd a (range M.phase) r) z
    Q⊆J '' U∧IsOpen (J '' U)∧Nonempty (DiskCoordinates U z):=by
  intro U
  obtain ⟨hzU,hEq⟩:=actual_true_relative_component_model_anchor hd hn ha T Ca M hX hr hs hz hM
  have hQ':Q⊆J '' U:=by
    intro w hw
    obtain ⟨v,hvK,he⟩:=Ca.Img.symm ▸ hQ hw
    have hv:Ca.J v∈connectedComponentIn (puzzleRegion hd Ca.a (range M.qa) s) (Ca.J z):=he.symm ▸ hQc hw
    have hvU:v∈U:=(hEq.symm ▸ (show v∈{v∈littleFill T.L|Ca.J v∈connectedComponentIn
        (puzzleRegion hd Ca.a (range M.qa) s) (Ca.J z)} from ⟨hvK,hv⟩)).1
    exact ⟨v,hvU,(hJ v).trans he⟩
  have hNorm:∀u∈range M.phase,‖u‖=1:=by rintro _ ⟨i,rfl⟩;exact M.unit i
  have hLand:∀u∈range M.phase,∃x:ℂ,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x):=by
    rintro _ ⟨i,rfl⟩
    exact ⟨M.za i,M.zaLand i⟩
  obtain ⟨hOpen,hBound⟩:=actual_puzzle_region_open_bounded hd ha.1 (finite_range M.phase) hNorm hLand r
  have hUo:IsOpen U:=hOpen.connectedComponentIn
  have hUb:Bornology.IsBounded U:=hBound.subset (connectedComponentIn_subset _ _)
  have hUf:IsPreconnected Uᶜ:=actual_puzzle_component_full hd ha.1 (finite_range M.phase) hNorm hLand hr z
  have hz':z∈U:=mem_connectedComponentIn hzU
  have hUs:=ActualLittleFillProperties.actual_full_target_simplyConnected hUo isPreconnected_connectedComponentIn hUb hUf ⟨z,hz'⟩
  exact ⟨hQ',J.isOpenMap _ hUo,actual_disk_coordinates hUo hUs hUb hz'⟩

/-- The transported original cell contains no other member of
the literal finite model postcritical family whenever its true
model relative slit component contains only the prescribed
member. The map is never assumed to move a compact Julia set. -/
theorem actual_transported_original_cell_sole_model_marks {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a:ℂ}(ha:a∈RepellingInfinite d)(T:TrackedReturn d hd a n)(Ca:ModelChart T)
    (J:ℂ≃ₜℂ)(hJ:∀z,J z=Ca.J z)
    {ι:Type}[Finite ι](M:TrueFiniteRelativeMarks T Ca ι)(hX:Nonempty ι)
    {r s:ℝ}(hr:0<r)(hs:0<s){z:ℂ}(hz:z∈littleFill T.L)
    (hM:Ca.J z∈puzzleRegion hd Ca.a (range M.qa) s)
    {P:Set ℂ}(hP:P⊆filledJuliaSet d Ca.a)
    (hS:connectedComponentIn (puzzleRegion hd Ca.a (range M.qa) s) (Ca.J z)∩P⊆{Ca.J z}):
    (J '' connectedComponentIn (puzzleRegion hd a (range M.phase) r) z)∩P⊆{J z}:=by
  obtain ⟨_,hEq⟩:=actual_true_relative_component_model_anchor hd hn ha T Ca M hX hr hs hz hM
  rintro w ⟨⟨v,hv,rfl⟩,hw⟩
  obtain ⟨v',hvK,he⟩:=Ca.Img.symm ▸ hP hw
  have hvv':v'=v:=J.injective ((hJ v').trans he)
  have hvK':v∈littleFill T.L:=hvv' ▸ hvK
  have hvM:Ca.J v∈connectedComponentIn (puzzleRegion hd Ca.a (range M.qa) s) (Ca.J z):=
    (hEq ▸ (show v∈connectedComponentIn (puzzleRegion hd a (range M.phase) r) z∩littleFill T.L from ⟨hv,hvK'⟩)).2
  have he':Ca.J v=Ca.J z:=hS ⟨hvM,(hJ v) ▸ hw⟩
  exact mem_singleton_iff.2 ((hJ v).trans (he'.trans (hJ z).symm))

end GeneralMultibrot.ActualNormalizedFilledEnd
