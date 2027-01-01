/- Every literal middle line of a genuine marked AF strip lies in
the full closed physical middle. If its point were inside any open
half-funnel, local lifting would send nearby true lower points into
that half-funnel; exact Sys triviality would then make its deck map a
translation and contradict the relative height. -/
module
public import GeneralMultibrot.ActualGlobalGeodesicMiddle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1500000

theorem actual_strip_axis_in_physical_middle {ι:Type}{Y:Set ℂ}
    {F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y F P h)
    (i:ι){z:ℂ}(hz:z.im=h i/2):
    P i z∈actualPhysicalMiddle (Y:=Y) P h:=by
  have hh:=H.pos i
  have hzS:z∈S (h i):=⟨by rw[hz];positivity,by rw[hz];linarith⟩
  refine ⟨(H.af i).maps hzS,?_⟩
  intro hzOff
  obtain ⟨j,w,hw,heq⟩:=mem_iUnion.1 hzOff
  have hwS:w∈S (h j):=CanonicalIdeal.half_sub (H.pos j) hw
  obtain ⟨T,T',L,hTz⟩:=(H.af i).exists_lift (H.af j) hzS hwS heq.symm
  have hN:T ⁻¹' S (h j/2)∈𝓝 z:=
    (L.d.continuousOn.continuousAt ((isOpen_S _).mem_nhds hzS))
      ((isOpen_S _).mem_nhds (hTz.symm ▸ hw))
  obtain ⟨ε,hε,hB⟩:=Metric.mem_nhds_iff.1 hN
  let t:=min (ε/2) (h i/4)
  have ht:0<t:=lt_min (half_pos hε) (by positivity)
  have htε:t<ε:=(min_le_left _ _).trans_lt (half_lt_self hε)
  have htH:t≤h i/4:=min_le_right _ _
  let z':ℂ:=z-(t:ℂ)*I
  have hz'L:z'∈S (h i/2):=by
    change 0<(z-(t:ℂ)*I).im∧(z-(t:ℂ)*I).im<h i/2
    simp [sub_im,mul_im,hz]
    constructor <;>linarith
  have hz'N:z'∈ball z ε:=by
    rw [mem_ball,dist_eq_norm]
    change ‖z-(t:ℂ)*I-z‖<ε
    rw [show z-(t:ℂ)*I-z=-(t:ℂ)*I by ring,norm_mul,norm_neg,norm_I,norm_real,Real.norm_of_nonneg ht.le,mul_one]
    exact htε
  have hTlow:T z'∈S (h j/2):=hB hz'N
  obtain ⟨hij,n,hDeck⟩:=H.triv L hz'L hTlow
  subst j
  have hTIm:(T z).im=z.im:=by rw [hDeck z hzS];simp
  rw [hTz,hz] at hTIm
  exact not_lt_of_ge hTIm.ge hw.2

end GeneralMultibrot.ActualNormalizedFilledEnd
