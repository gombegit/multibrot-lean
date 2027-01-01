/- Reciprocal exterior charts as in ActualExteriorInverseScale; narrower independent import cone. The additional Schwarz upper capacity and two-sided exterior physical distance estimates below give direct near-class funnel thickness without an annular-uniformization radius comparison. -/
module
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
public import GeneralMultibrot.UnboundedChartDistortion
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import Mathlib.Analysis.Complex.Schwarz
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualPrimitiveExteriorCoreThickness

def reciprocalExterior (φ:ℂ→ℂ)(p w:ℂ):ℂ:=if w=0 then 0 else (φ w⁻¹-p)⁻¹

theorem actual_reciprocal_exterior_chart {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){p:ℂ}(hp:p∈K):
    ∃lam:ℂ,lam≠0∧
      HasDerivAt (reciprocalExterior φ p) lam⁻¹ 0∧
      DifferentiableOn ℂ (reciprocalExterior φ p) (ball 0 1)∧
      InjOn (reciprocalExterior φ p) (ball 0 1):=by
  obtain ⟨lam,hlam,hNorm⟩:=E.phi_norm
  let g:=reciprocalExterior φ p
  have hSmall:Tendsto (fun w:ℂ=>p/w) (cobounded ℂ) (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=p)).mul (tendsto_inv₀_cobounded (α:=ℂ))
  have hRatio:Tendsto (fun w:ℂ=>(φ w-p)/w) (cobounded ℂ) (𝓝 lam):=by
    simpa [sub_div] using hNorm.sub hSmall
  have hgDer:HasDerivAt g lam⁻¹ 0:=by
    rw [hasDerivAt_iff_tendsto_slope]
    have hr:=hRatio.comp (tendsto_inv₀_nhdsNE_zero (α:=ℂ))
    have hi: Tendsto (fun w:ℂ=>((φ w⁻¹-p)/w⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 lam⁻¹):=
      (tendsto_inv₀ hlam).comp hr
    refine hi.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℂ)ᶜ) (a:=(0:ℂ))] with w hw
    have hw0:w≠0:=hw
    simp [slope,g,reciprocalExterior,hw0,div_eq_mul_inv,smul_eq_mul]
  have hG0:g 0=0:=by simp [g,reciprocalExterior]
  have hInv(w:ℂ)(hw:w∈ball (0:ℂ) 1)(h:w≠0):w⁻¹∈exterior:=by
    change 1<‖w⁻¹‖
    rw [norm_inv,one_lt_inv₀ (norm_pos_iff.2 h)]
    exact mem_ball_zero_iff.1 hw
  have hPhiNe(w:ℂ)(hw:w∈exterior):φ w-p≠0:=
    sub_ne_zero.2 (fun H=>E.phi_maps hw (H.symm ▸ hp))
  have hGD:DifferentiableOn ℂ g (ball 0 1):=by
    intro w hw
    by_cases h:w=0
    · subst w;exact hgDer.differentiableAt.differentiableWithinAt
    · have hInvD:HasDerivAt (fun z:ℂ=>z⁻¹) (-(w^2)⁻¹) w:=
        (hasDerivAt_inv h)
      have hφ: DifferentiableAt ℂ φ w⁻¹:=E.phi_diff.differentiableAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (hInv w hw h))
      have hD:=((hφ.comp w hInvD.differentiableAt).sub_const p).inv (hPhiNe _ (hInv w hw h))
      refine (hD.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds h] with z hz
      simp [g,reciprocalExterior,hz]
  have hGI:InjOn g (ball 0 1):=by
    intro w hw z hz he
    by_cases hw0:w=0
    · subst w
      by_contra hz0
      have hzNe:z≠0:=Ne.symm hz0
      have H:g z=(φ z⁻¹-p)⁻¹:=if_neg hzNe
      rw [hG0,H] at he
      exact (inv_ne_zero (hPhiNe _ (hInv z hz hzNe))) he.symm
    · by_cases hz0:z=0
      · subst z
        have H:g w=(φ w⁻¹-p)⁻¹:=if_neg hw0
        rw [hG0,H] at he
        exact False.elim ((inv_ne_zero (hPhiNe _ (hInv w hw hw0))) he)
      · change (if w=0 then 0 else (φ w⁻¹-p)⁻¹)=(if z=0 then 0 else (φ z⁻¹-p)⁻¹) at he
        rw [if_neg hw0,if_neg hz0] at he
        exact inv_injective (E.phi_inj (hInv w hw hw0) (hInv z hz hz0)
          (by have H:=inv_injective he;linear_combination H))
  exact ⟨lam,hlam,hgDer,hGD,hGI⟩

theorem actual_exterior_capacity_diameter {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){p:ℂ}(hp:p∈K){lam:ℂ}(hlam:lam≠0)
    (hDer:HasDerivAt (reciprocalExterior φ p) lam⁻¹ 0)
    (hG:DifferentiableOn ℂ (reciprocalExterior φ p) (ball 0 1))
    (hI:InjOn (reciprocalExterior φ p) (ball 0 1)):
    Metric.diam K≤8*‖lam‖:=by
  let g:=reciprocalExterior φ p
  have hg0:g 0=0:=by simp [g,reciprocalExterior]
  have hquarter:=KoebeQuarter.quarter hG hI
  rw [show (reciprocalExterior φ p) 0=0 from hg0,hDer.deriv,norm_inv] at hquarter
  have hL:0<‖lam‖:=norm_pos_iff.2 hlam
  have hP:∀t∈K,dist t p≤4*‖lam‖:=by
    intro t ht
    by_cases he:t=p
    · rw [he,dist_self];positivity
    · have hn:0<dist t p:=dist_pos.2 he
      by_contra! h
      have hsmall: (t-p)⁻¹∈ball (0:ℂ) (‖lam‖⁻¹/4):=by
        rw [mem_ball_zero_iff,norm_inv,←dist_eq_norm]
        apply (lt_div_iff₀ (by norm_num :0<(4:ℝ))).2
        rw [inv_eq_one_div]
        rw [show ‖lam‖⁻¹=1/‖lam‖ from (one_div _).symm]
        apply (lt_div_iff₀ hL).2
        have hh:4*‖lam‖/dist t p<1:=(div_lt_one hn).2 h
        convert hh using 1;ring
      obtain ⟨w,hw,heq⟩:=hquarter hsmall
      have hw0:w≠0:=by
        intro H
        rw [H,show reciprocalExterior φ p 0=0 from hg0] at heq
        exact (inv_ne_zero (sub_ne_zero.2 he)) heq.symm
      have hwe:w⁻¹∈exterior:=by
        change 1<‖w⁻¹‖
        rw [norm_inv,one_lt_inv₀ (norm_pos_iff.2 hw0)]
        exact mem_ball_zero_iff.1 hw
      have heq':(φ w⁻¹-p)⁻¹=(t-p)⁻¹:=by simpa [reciprocalExterior,hw0] using heq
      have he'':φ w⁻¹=t:=by have H:=inv_injective heq';linear_combination H
      exact E.phi_maps hwe (he''.symm ▸ ht)
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  have hT:=dist_triangle x p y
  rw [dist_comm p y] at hT
  linarith [hP x hx,hP y hy]

/-- The reciprocal image contains the disk of inverse diameter;
Schwarz applied to its genuine holomorphic inverse gives the
capacity upper bound. No boundary extension of the exterior. -/
theorem actual_exterior_capacity_upper {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K){p:ℂ}(hp:p∈K)(hd:0<Metric.diam K)
    {lam:ℂ}(hlam:lam≠0)
    (hDer:HasDerivAt (reciprocalExterior φ p) lam⁻¹ 0)
    (hG:DifferentiableOn ℂ (reciprocalExterior φ p) (ball 0 1))
    (hI:InjOn (reciprocalExterior φ p) (ball 0 1)):
    ‖lam‖≤Metric.diam K:=by
  let g:=reciprocalExterior φ p
  let D:=ball (0:ℂ) 1
  have hg0:g 0=0:=by simp[g,reciprocalExterior]
  have h0D:(0:ℂ)∈D:=mem_ball_self one_pos
  let r:ℝ:=(Metric.diam K)⁻¹
  have hr:0<r:=inv_pos.mpr hd
  have hIn:ball (0:ℂ) r⊆g ''D:=by
    intro y hy
    by_cases h:y=0
    · subst y;exact ⟨0,h0D,hg0⟩
    let x:=p+y⁻¹
    have hxK:x∉K:=by
      intro hx
      have hdist:dist x p≤Metric.diam K:=Metric.dist_le_diam_of_mem hK.isBounded hx hp
      rw[show dist x p=‖y‖⁻¹ by dsimp[x];rw[dist_eq_norm,add_sub_cancel_left,norm_inv]] at hdist
      have hyN:‖y‖<r:=mem_ball_zero_iff.1 hy
      have hy0:0<‖y‖:=norm_pos_iff.2 h
      have hBad:Metric.diam K<‖y‖⁻¹:=by
        rw[inv_eq_one_div]
        apply (lt_div_iff₀ hy0).2
        have hM:= (lt_div_iff₀ hd).1 (show ‖y‖<1/Metric.diam K by simpa only [r,inv_eq_one_div] using hyN)
        simpa only [mul_comm] using hM
      exact (not_lt_of_ge hdist) hBad
    let u:ℂ:=(θ x)⁻¹
    have hxθ:1<‖θ x‖:=E.theta_maps hxK
    have hθ0:θ x≠0:=norm_ne_zero_iff.1 (zero_lt_one.trans hxθ).ne'
    have hu0:u≠0:=inv_ne_zero hθ0
    have hu:u∈D:=by
      rw[mem_ball_zero_iff,show ‖u‖=‖θ x‖⁻¹ by simp[u,norm_inv]]
      exact inv_lt_one_of_one_lt₀ hxθ
    refine ⟨u,hu,?_⟩
    rw[show g u=(φ u⁻¹-p)⁻¹ by simp[g,reciprocalExterior,hu0],show u⁻¹=θ x by simp[u],E.right x hxK]
    simp[x]
  let f:=invFunOn g D
  have hf0:f 0=0:=by
    change invFunOn g D 0=0
    calc invFunOn g D 0=invFunOn g D (g 0):=congrArg _ hg0.symm
      _=0:=hI.leftInvOn_invFunOn h0D
  have hfD:DifferentiableOn ℂ f (ball (0:ℂ) r):=
    (DifferentiableOn.invFunOn hG isOpen_ball hI).mono hIn
  have hfMap:MapsTo f (ball (0:ℂ) r) (closedBall (f 0) 1):=by
    intro z hz
    rw[hf0]
    exact ball_subset_closedBall (invFunOn_mem (hIn hz))
  have hdInv:=TauCeti.hasDerivAt_invFunOn hG isOpen_ball hI h0D
  rw[show reciprocalExterior φ p 0=0 from hg0,hDer.deriv,inv_inv] at hdInv
  have hs:=Complex.norm_deriv_le_div_of_mapsTo_ball hfD hfMap hr
  change ‖deriv (invFunOn g D) 0‖≤1/r at hs
  rw[hdInv.deriv,one_div,show r⁻¹=Metric.diam K by simp[r]] at hs
  exact hs

/-- Exact relative separation from an ordinary exterior level.
The explicit Harnack distortion constant is uniform in the hole. -/
def exteriorGrowth (r:ℝ):ℝ:=Real.exp (((1+r)/(1-r))*(1-Real.log (1/4:ℝ)))

theorem actual_exterior_relative_separation {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){q x:ℂ}(hq:q∈K)(hx:x∉K)
    {r:ℝ}(hr0:0<r)(hr1:r<1)(hr:‖(θ x)⁻¹‖≤r):
    Metric.diam K/(8*exteriorGrowth r)≤dist x q:=by
  obtain ⟨lam,hlam,hDer,hG,hI⟩:=actual_reciprocal_exterior_chart E hq
  have hCap:=actual_exterior_capacity_diameter E hq hlam hDer hG hI
  have hL:0<‖lam‖:=norm_pos_iff.2 hlam
  have hD:0<dist x q:=dist_pos.2 (fun h=>hx (h.symm ▸ hq))
  have hθ:1<‖θ x‖:=E.theta_maps hx
  have hθ0:θ x≠0:=norm_ne_zero_iff.1 (one_pos.trans hθ).ne'
  have hGrowth:=UnboundedChartDistortion.schlicht_difference_upper
    (hG.analyticOnNhd isOpen_ball) hI hr0.le hr1 hr
  rw[show reciprocalExterior φ q 0=0 by simp[reciprocalExterior],
      show reciprocalExterior φ q (θ x)⁻¹=(x-q)⁻¹ by simp[reciprocalExterior,inv_ne_zero hθ0,E.right x hx],
      sub_zero,hDer.deriv,norm_inv,norm_inv,←dist_eq_norm] at hGrowth
  change (dist x q)⁻¹≤‖lam‖⁻¹*exteriorGrowth r at hGrowth
  have hGpos:0<exteriorGrowth r:=Real.exp_pos _
  have hInv:‖lam‖/exteriorGrowth r≤dist x q:=by
    rw[inv_eq_one_div,inv_eq_one_div] at hGrowth
    rw[one_div_mul_eq_div] at hGrowth
    have hM:‖lam‖≤exteriorGrowth r*dist x q:=by simpa using (div_le_div_iff₀ hD hL).1 hGrowth
    exact (div_le_iff₀ hGpos).2 (by simpa[mul_comm] using hM)
  calc Metric.diam K/(8*exteriorGrowth r)≤(8*‖lam‖)/(8*exteriorGrowth r):=
        div_le_div_of_nonneg_right hCap (by positivity)
    _=‖lam‖/exteriorGrowth r:=by ring
    _≤_:=hInv

/-- Actual outer radius in terms of the same compact diameter and
ordinary exterior level; no moving analytic frame needed. -/
theorem actual_exterior_relative_radius {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K){q x:ℂ}(hq:q∈K)(hx:x∉K)
    (hd:0<Metric.diam K){R:ℝ}(hR:‖θ x‖≤R):
    dist x q≤4*R*Metric.diam K:=by
  obtain ⟨lam,hlam,hDer,hG,hI⟩:=actual_reciprocal_exterior_chart E hq
  have hCap:=actual_exterior_capacity_upper E hK hq hd hlam hDer hG hI
  have hL:0<‖lam‖:=norm_pos_iff.2 hlam
  have hD:0<dist x q:=dist_pos.2 (fun h=>hx (h.symm ▸ hq))
  have hθ:1<‖θ x‖:=E.theta_maps hx
  have hθp:0<‖θ x‖:=one_pos.trans hθ
  have hθ0:θ x≠0:=norm_ne_zero_iff.1 hθp.ne'
  have hu:(θ x)⁻¹∈ball (0:ℂ) 1:=by rw[mem_ball_zero_iff,norm_inv];exact inv_lt_one_of_one_lt₀ hθ
  have hGrowth:=UnboundedChartDistortion.schlicht_difference_lower
    (hG.analyticOnNhd isOpen_ball) hI hu
  rw[show reciprocalExterior φ q 0=0 by simp[reciprocalExterior],
      show reciprocalExterior φ q (θ x)⁻¹=(x-q)⁻¹ by simp[reciprocalExterior,inv_ne_zero hθ0,E.right x hx],
      sub_zero,hDer.deriv] at hGrowth
  simp only [norm_inv,←dist_eq_norm] at hGrowth
  have hGrowth':1/(4*‖lam‖*‖θ x‖)≤1/dist x q:=by
    have hEq:‖θ x‖⁻¹*‖lam‖⁻¹/4=1/(4*‖lam‖*‖θ x‖):=by field_simp [hθp.ne',hL.ne'] <;> ring
    rw[hEq,inv_eq_one_div] at hGrowth
    exact hGrowth
  have hDist:dist x q≤4*‖lam‖*‖θ x‖:=
    (div_le_div_iff_of_pos_left one_pos (by positivity) hD).1 hGrowth'
  exact hDist.trans (by nlinarith[mul_le_mul hCap hR hθp.le hd.le])
end GeneralMultibrot.ActualPrimitiveExteriorCoreThickness
