/- Transfer the boundary-only hyperbolic cover bound back to
the true physical parameter copy through its SAME conformal
disk centered at the defining center. The resulting Euclidean
diameter is a degree-only constant times the genuine conformal
radius, provided the number/radius of boundary patches is
uniform. No global tuning homeomorphism is used. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryHyperbolicDiameter
public import GeneralMultibrot.UnboundedKoebeGrowth
import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualPrimitiveBoundaryHyperbolicDiameter
open GeneralMultibrot.UnboundedKoebeGrowth
namespace GeneralMultibrot.ActualPrimitiveBoundaryCoverPhysicalDiameter
set_option maxHeartbeats 3000000

/-- Relative boundary and ambient boundary agree under the
literal conformal map for a compact set strictly inside its
open chart. This transports actual ambient boundary points
to the precise disk boundary used in the cover theorem. -/
theorem actual_conformal_compact_frontier_image
    {U N:Set ℂ}(hU:IsOpen U)(hN:IsCompact N)(hNU:N⊆U)
    {g:ℂ→ℂ}(hg:DifferentiableOn ℂ g U)(hi:InjOn g U):
    frontier (g '' N)=g ''frontier N:=by
  have hImage:IsCompact (g ''N):=hN.image_of_continuousOn (hg.continuousOn.mono hNU)
  have hInt:interior (g ''N)=g '' interior N:=by
    apply subset_antisymm
    · rintro z hz
      obtain ⟨x,hx,rfl⟩:=interior_subset hz
      let V:=U∩g⁻¹'interior (g ''N)
      have hVo:IsOpen V:=hg.continuousOn.isOpen_inter_preimage hU isOpen_interior
      have hxV:x∈V:=⟨hNU hx,hz⟩
      have hVN:V⊆N:=by
        intro t ht
        obtain ⟨y,hy,he⟩:=interior_subset ht.2
        exact (hi (hNU hy) ht.1 he) ▸ hy
      exact mem_image_of_mem _ (interior_maximal hVN hVo hxV)
    · have hI:interior N⊆U:=interior_subset.trans hNU
      exact interior_maximal (image_mono interior_subset)
        (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_interior (hg.mono hI) (hi.mono hI))
  rw[frontier,frontier,hImage.isClosed.closure_eq,hN.isClosed.closure_eq,hInt]
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hne⟩
    exact ⟨x,⟨hx,fun h=>hne (mem_image_of_mem _ h)⟩,rfl⟩
  · rintro ⟨x,⟨hx,hnot⟩,rfl⟩
    refine ⟨mem_image_of_mem _ hx,?_⟩
    rintro ⟨y,hy,he⟩
    exact hnot (hi (hNU (interior_subset hy)) (hNU hx) he ▸ hy)

/-- Exact uniform physical diameter from the finite boundary
cover, measured in the conformal radius |f'(0)| of the actual
parameter disk. The exponential constant only uses the
number of balls and their hyperbolic radius. -/
theorem actual_physical_diameter_from_boundary_cover
    {A:Set ℂ}(hA:IsCompact A)(hAc:IsPreconnected A)(hD:A⊆ball (0:ℂ) 1)(h0:0∈A)
    {I:Type*}[Fintype I](c:I→ℂ)(hC:∀i,‖c i‖<1)
    {R:ℝ}(hR:0≤R)
    (hCover:∀z∈frontier A,∃i,dd (c i) z≤R)
    {f:ℂ→ℂ}(hf:DifferentiableOn ℂ f (ball 0 1))(hfi:InjOn f (ball 0 1)):
    let D:=2*(Fintype.card I:ℝ)*R
    let r:=(Real.exp D-1)/(Real.exp D+1)
    Metric.diam (f ''A)≤(2/(1-r)^2)*‖deriv f 0‖:=by
  let D:=2*(Fintype.card I:ℝ)*R
  let r:=(Real.exp D-1)/(Real.exp D+1)
  have hD0:0≤D:=by dsimp[D];positivity
  have hE:1≤Real.exp D:=by rw[←Real.exp_zero];exact Real.exp_le_exp.mpr hD0
  have hr0:0≤r:=div_nonneg (sub_nonneg.mpr hE) (by positivity)
  have hr1:r<1:=by
    apply (div_lt_iff₀ (show 0<Real.exp D+1 by positivity)).2
    linarith
  have hDist:=actual_boundary_cover_bounds_hyperbolic_diameter hA hAc hD c hC hR hCover
  have hRad:∀z∈A,‖z‖≤r:=by
    intro z hz
    have hzd:=mem_ball_zero_iff.1 (hD hz)
    have he:dd 0 z≤D:=hDist 0 h0 z hz
    have h:=Real.exp_le_exp.mpr he
    rw[exp_dd_zero hzd,E] at h
    apply (le_div_iff₀ (show 0<Real.exp D+1 by positivity)).2
    have he':1+‖z‖≤Real.exp D*(1-‖z‖):=(div_le_iff₀ (by linarith)).1 h
    nlinarith
  have hBd:∀z∈A,‖f z-f 0‖≤‖deriv f 0‖/(1-r)^2:=by
    intro z hz
    have hzd:=mem_ball_zero_iff.1 (hD hz)
    have hG:=growth hf hfi hzd
    refine hG.trans ?_
    have hh:(1-r)^2≤(1-‖z‖)^2:=pow_le_pow_left₀ (by linarith) (by linarith [hRad z hz]) _
    apply div_le_div₀ (norm_nonneg _) (mul_le_of_le_one_right (norm_nonneg _) hzd.le)
      (pow_pos (by linarith) _) hh
  dsimp
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
  rw[dist_eq_norm]
  have he:‖f z-f w‖≤‖f z-f 0‖+‖f w-f 0‖:=by
    have h:=dist_triangle (f z) (f 0) (f w)
    simpa only[dist_eq_norm,norm_sub_rev (f 0) (f w)] using h
  exact he.trans ((add_le_add (hBd z hz) (hBd w hw)).trans_eq (by ring))
end GeneralMultibrot.ActualPrimitiveBoundaryCoverPhysicalDiameter
