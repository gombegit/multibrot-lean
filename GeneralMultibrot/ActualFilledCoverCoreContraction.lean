/- Local strict contraction on a filled source disk followed by its
genuine marked holomorphic inclusion into the target surface. The
inclusion need not be injective; exact proper cover, a physical
omitted point, and thick-core proximity give the strict factor. -/
module
public import GeneralMultibrot.ActualCoreInverseCoverMap
public import GeneralMultibrot.ActualThickCoreHyperbolicNear
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.ActualHyperbolicCoverArea
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 2000000

theorem actual_filled_cover_core_contraction {R μ:ℝ}(hR:0≤R)(hμ:0<μ):
    ∃k:ℝ,0<k∧k<1∧∀{U T S K:Set ℂ}{g ι:ℂ→ ℂ}
      (hU:IsOpen U)(hT:IsOpen T)(hS:IsOpen S)(hUT:U⊆T)
      (C:UnboundedCuspTheory.Cov g U S)(hgM:MapsTo g U S)
      (hι:DifferentiableOn ℂ ι T)(hιm:MapsTo ι T S)
      (hK:IsPreconnected K){p q:ℂ},p∈K→ q∈K→ p∈U→ q∉U→ g p∈S→
      ∀{P:ℂ→ ℂ},Univ T P→ P 0=p→
      ∀s:ℝ,0<s→ K⊆closedBall p (R*s)→ (∀z∈K,ball z (μ*s)⊆T)→
      lam S (ι p)*‖deriv ι p‖≤k*‖deriv g p‖*lam S (g p):=by
  obtain ⟨k,hk0,hk1,H⟩:=actual_thick_core_omission_contraction hR hμ
  refine ⟨k,hk0,hk1,?_⟩
  intro U T S K g ι hU hT hS hUT C hgM hι hιm hK p q hp hq hpU hqU hpS P hP hP0 s hs hBall hThick
  have hpT:=hUT hpU
  have hStrict:=H hU hT hUT hP hK p q hp hq hpU hqU hP0 s hs hBall hThick
  have hCov:=actual_lam_cover hS C hgM hpU
  change lam S (g p)*‖deriv g p‖=lam U p at hCov
  let f:=fun z=>ι (P z)
  have hf:DifferentiableOn ℂ f (ball 0 1):=hι.comp hP.diff hP.maps
  have hfM:MapsTo f (ball 0 1) S:=hιm.comp hP.maps
  have hfD:deriv f 0=deriv ι p*deriv P 0:=by
    have hPt:P 0∈T:=hP0.symm ▸ hpT
    have HH:=((hι.differentiableAt (hT.mem_nhds hPt)).hasDerivAt).comp 0
      ((hP.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt)
    rw [hP0] at HH
    exact HH.deriv
  have hSchwarz:=lam_mul_le hf hfM h00
  change lam S (ι (P 0))*‖deriv f 0‖≤2/(1-‖(0:ℂ)‖^2) at hSchwarz
  rw [hP0,hfD,norm_mul,norm_zero,zero_pow (by norm_num),sub_zero,div_one] at hSchwarz
  have hBase:=hP.lam_mul hT h00
  rw [hP0,norm_zero,zero_pow (by norm_num),sub_zero,div_one] at hBase
  have hDerPos:0<‖deriv P 0‖:=norm_pos_iff.2 (hP.deriv_ne _ h00)
  have hNonexp:lam S (ι p)*‖deriv ι p‖≤lam T p:=by
    apply (mul_le_mul_iff_right₀ hDerPos).1
    calc
      _=lam S (ι p)*(‖deriv ι p‖*‖deriv P 0‖):=by ring
      _≤2:=hSchwarz
      _=_:=by rw [mul_comm,hBase]
  exact hNonexp.trans (hStrict.trans_eq (by rw [←hCov]; ring))

end GeneralMultibrot.ActualCircleEnergySeparation
