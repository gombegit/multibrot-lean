/- Boundary-only uniform hyperbolic diameter control, with NO
assumption that the ambient frontier is connected or locally
connected. This is essential for using only verified boundary
class labels instead of a global tuning homeomorphism. -/
module
public import GeneralMultibrot.ActualPrimitiveBusemannFrontierLevels
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped BigOperators ENNReal
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualPrimitiveDiskBusemann
open GeneralMultibrot.ActualPrimitiveBusemannFrontierLevels
namespace GeneralMultibrot.ActualPrimitiveBoundaryHyperbolicDiameter
set_option maxHeartbeats 3000000

private theorem actual_busemann_continuous_on_disk {ζ:ℂ}(hζ:‖ζ‖=1):
    ContinuousOn (buse ζ) (ball (0:ℂ) 1):=by
  have hd:∀z∈ball (0:ℂ) 1,‖z-ζ‖^2≠0:=by
    intro z hz
    have h:=mem_ball_zero_iff.1 hz
    have hne:z-ζ≠0:=by
      intro he
      rw[sub_eq_zero.1 he,hζ] at h
      exact lt_irrefl _ h
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hne)
  have hP:ContinuousOn (poiss ζ) (ball (0:ℂ) 1):=by
    change ContinuousOn (fun z : ℂ => (1 - ‖z‖ ^ 2) / ‖z - ζ‖ ^ 2) (ball (0:ℂ) 1)
    exact (continuousOn_const.sub (continuousOn_id.norm.pow 2)).div
      ((continuousOn_id.sub continuousOn_const).norm.pow 2) hd
  exact hP.log fun z hz=>(actual_disk_poiss_pos hζ (mem_ball_zero_iff.1 hz)).ne' 

/-- If the actual ambient boundary is covered by M hyperbolic
balls of one fixed radius R in the SAME conformal parameter disk,
then the entire compact connected set has hyperbolic diameter
at most 2MR. This remains true for disconnected frontiers.
No differentiability or homeomorphism of the parameter set is
used. The proof is one-dimensional measure of projected intervals. -/
theorem actual_boundary_cover_bounds_hyperbolic_diameter
    {A:Set ℂ}(hA:IsCompact A)(hAc:IsPreconnected A)(hD:A⊆ball (0:ℂ) 1)
    {I:Type*}[Fintype I](c:I→ℂ)(hC:∀i,‖c i‖<1)
    {R:ℝ}(hR:0≤R)
    (hCover:∀z∈frontier A,∃i,dd (c i) z≤R):
    ∀x∈A,∀y∈A,dd x y≤2*(Fintype.card I:ℝ)*R:=by
  classical
  intro x hx y hy
  have hxD:=mem_ball_zero_iff.1 (hD hx)
  have hyD:=mem_ball_zero_iff.1 (hD hy)
  obtain ⟨ζ,hζ,hDist⟩:=actual_buse_realizes_distance hxD hyD
  let b:=buse ζ
  have hCon:IsPreconnected (b ''A):=
    hAc.image b ((actual_busemann_continuous_on_disk hζ).mono hD)
  have hI:Icc (b x) (b y)⊆b ''A:=
    hCon.Icc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  have hFront:b ''A=b ''frontier A:=actual_busemann_frontier_image hA hD hζ
  let V(i:I):Set ℝ:=Icc (b (c i)-R) (b (c i)+R)
  have hCoverI:Icc (b x) (b y)⊆⋃i,V i:=by
    intro u hu
    have huA:=hI hu
    rw[hFront] at huA
    obtain ⟨z,hz,rfl⟩:=huA
    have hzA:z∈A:=hA.isClosed.closure_eq ▸ frontier_subset_closure hz
    obtain ⟨i,hi⟩:=hCover z hz
    have hLip:|b z-b (c i)|≤R:=
      (actual_buse_is_lipschitz hζ (hC i) (mem_ball_zero_iff.1 (hD hzA))).trans hi
    have he:=abs_le.1 hLip
    exact mem_iUnion.2 ⟨i,⟨by linarith [he.1],by linarith [he.2]⟩⟩
  have hMeasure:volume (Icc (b x) (b y))≤∑i,volume (V i):=
    (measure_mono hCoverI).trans (measure_iUnion_fintype_le volume _)
  have hLm:0≤b y-b x:=by change 0≤buse ζ y-buse ζ x;rw[hDist];exact dd_nonneg hxD hyD
  have hVol(i:I):volume (V i)=ENNReal.ofReal (2*R):=by
    dsimp[V];rw[Real.volume_Icc];congr 1;ring
  have hF:∑i,volume (V i)≠∞:=ENNReal.sum_ne_top.2 fun i hi=>by rw[hVol];exact ENNReal.ofReal_ne_top
  have hReal:=ENNReal.toReal_mono hF hMeasure
  rw[Real.volume_Icc,ENNReal.toReal_ofReal hLm,ENNReal.toReal_sum (fun i hi=>by rw[hVol];exact ENNReal.ofReal_ne_top)] at hReal
  simp only[hVol,ENNReal.toReal_ofReal (mul_nonneg (by norm_num:0≤(2:ℝ)) hR),Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hReal
  change buse ζ y-buse ζ x≤_ at hReal
  rw[hDist] at hReal
  exact hReal.trans_eq (by ring)
end GeneralMultibrot.ActualPrimitiveBoundaryHyperbolicDiameter
