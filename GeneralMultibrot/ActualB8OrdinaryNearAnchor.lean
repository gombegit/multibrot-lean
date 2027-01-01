/- Quantitative ordinary child access on the SAME chosen based
strip. The integer phase shift is applied to the unrotated
ordinary exterior parameter, never to the physical chart. -/
module
public import GeneralMultibrot.ActualB8OrdinaryStripLifts
public import GeneralMultibrot.ActualPositiveLinkNearMiddle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 5000000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_end_transport_regular {Y Y':Set ℂ}{N N':Filter ℂ}
    {P Q ρ:ℂ→ℂ}{h k:ℝ}(A:AF Y N P h)(B:AF Y' N' Q k)
    (hYo:IsOpen Y)(hρd:DifferentiableOn ℂ ρ Y)(hρn:∀z∈Y,deriv ρ z≠0)
    (τ:EndTransport P Q ρ h k):∀z∈S h,deriv τ.T z≠0:=by
  intro z hz
  have hA:HasDerivAt P (deriv P z) z:=(A.diff.differentiableAt ((isOpen_S h).mem_nhds hz)).hasDerivAt
  have hB:HasDerivAt Q (deriv Q (τ.T z)) (τ.T z):=
    (B.diff.differentiableAt ((isOpen_S k).mem_nhds (τ.m hz))).hasDerivAt
  have hρ:HasDerivAt ρ (deriv ρ (P z)) (P z):=(hρd.differentiableAt (hYo.mem_nhds (A.maps hz))).hasDerivAt
  have hτ:HasDerivAt τ.T (deriv τ.T z) z:=(τ.d.differentiableAt ((isOpen_S h).mem_nhds hz)).hasDerivAt
  have hEq:Q∘τ.T=ᶠ[𝓝 z]ρ∘P:=by
    filter_upwards [(isOpen_S h).mem_nhds hz] with w hw
    exact τ.c _ hw
  have H:HasDerivAt (Q∘τ.T) (deriv ρ (P z)*deriv P z) z:=
    (hρ.comp z hA).congr_of_eventuallyEq hEq
  have H':deriv ρ (P z)*deriv P z=deriv Q (τ.T z)*deriv τ.T z:=H.unique (hB.comp z hτ)
  intro e
  exact (mul_ne_zero (hρn _ (A.maps hz)) (A.deriv_ne _ hz)) (by rw[H',e,mul_zero])

theorem actual_normalized_filled_projection_regular {Y K:Set ℂ}(B:FilledEnd Y K)
    {b:ℂ}(D:DiskCoordinates B.D b):
    DifferentiableOn ℂ (B.Q∘D.φ) 𝔻∧∀z∈𝔻,deriv (B.Q∘D.φ) z≠0:=by
  refine ⟨B.Qdiff.comp D.φd D.φb.mapsTo,?_⟩
  intro z hz
  have hφ:deriv D.φ z≠0:=ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D.φd D.φb.injOn hz
  have hQ:=B.Qregular _ (D.φb.mapsTo hz)
  rw[((B.Qdiff.differentiableAt (B.Dopen.mem_nhds (D.φb.mapsTo hz))).hasDerivAt.comp z
    (D.φd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv]
  exact mul_ne_zero hQ hφ

/-- Precompose only by a literal INTEGER shift to normalize the
chosen ordinary lift at the fixed imaginary midpoint. -/
theorem actual_uniform_shifted_near_ordinary_lift {m H θ C:ℝ}
    (hm:0<m)(hH:0<H)(hθ:0<θ)(hC:0≤C):
    ∃B:ℝ,0<B∧∀{h:ℝ}(hmh:m≤h)(hhH:h≤H)
      {Λ g:ℂ→ℂ}(hΛd:DifferentiableOn ℂ Λ (S θ))(hΛm:MapsTo Λ (S θ) (S h))
      (hΛp:∀z∈S θ,Λ (z+1)=Λ z+1)
      (hgd:DifferentiableOn ℂ g (S h))(hgm:MapsTo g (S h) 𝔻)
      {w:ℂ}(hw:w∈S h)(hwIm:w.im=h/2)(hwC:dd 0 (g w)≤C),
    ∃k:ℤ,
      let F:=fun z:ℂ=>Λ (z+(k:ℂ))
      DifferentiableOn ℂ F (S θ)∧MapsTo F (S θ) (S h)∧
        (∀z∈S θ,F (z+1)=F z+1)∧dd 0 (g (F ((θ/2:ℝ)*I)))≤B:=by
  obtain ⟨B₀,hB₀,hNear⟩:=actual_positive_link_pull_near_anchor hm hH hθ hC
  refine ⟨B₀+π/θ,by positivity,?_⟩
  intro h hmh hhH Λ g hΛd hΛm hΛp hgd hgm w hw hwIm hwC
  obtain ⟨z,hz,hzi,hzB⟩:=hNear hmh hhH le_rfl hΛd hΛm hΛp hgd hgm hw hwIm hwC
  let k:ℤ:=⌊z.re⌋
  let x:ℂ:=(θ/2:ℝ)*I
  let v:=x+(k:ℂ)
  have hx:x∈S θ:=by simp[x,S,hθ]
  have hv:v∈S θ:=add_mem hx k
  have hvi:v.im=θ/2:=by simp[v,x]
  have hVr:v.re=(k:ℝ):=by simp[v,x]
  have hDist:|z.re-v.re|≤1:=by
    rw[hVr]
    change |Int.fract z.re|≤1
    rw[abs_of_nonneg (Int.fract_nonneg z.re)]
    exact (Int.fract_lt_one z.re).le
  have hGd:DifferentiableOn ℂ (g∘Λ) (S θ):=hgd.comp hΛd hΛm
  have hGm:MapsTo (g∘Λ) (S θ) 𝔻:=hgm.comp hΛm
  have H₁:=actual_holo_strip_distance hθ hGd hGm hz hv
  have H₂:=actual_strip_axis_distance hθ le_rfl hzi hvi
  have H₃:π*|z.re-v.re|/θ≤π/θ:=
    div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hDist Real.pi_pos.le) hθ.le
  have H₄:=dd_tri (show ‖(0:ℂ)‖<1 by simp)
    (mem_ball_zero_iff.1 (hGm hz)) (mem_ball_zero_iff.1 (hGm hv))
  have hM:MapsTo (fun z:ℂ=>z+(k:ℂ)) (S θ) (S θ):=fun z hz=>add_mem hz k
  refine ⟨k,hΛd.comp (by fun_prop) hM,hΛm.comp hM,?_,?_⟩
  · intro t ht
    change Λ (t+1+(k:ℂ))=Λ (t+(k:ℂ))+1
    rw[show t+1+(k:ℂ)=t+(k:ℂ)+1 by ring,hΛp _ (hM ht)]
  · change dd 0 (g (Λ v))≤B₀+π/θ
    change dd (g (Λ z)) (g (Λ v))≤_ at H₁
    change dd 0 (g (Λ v))≤dd 0 (g (Λ z))+dd (g (Λ z)) (g (Λ v)) at H₄
    linarith

end GeneralMultibrot.ActualPhaseAB10
