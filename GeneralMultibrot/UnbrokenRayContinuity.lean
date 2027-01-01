/-
Actual periodic external-ray motion across escaping parameters with no phase
collision. Uniform convex-domain lifting gives true joint continuity on the
physical ray, and not a collection of unrelated scalar branches.
-/
module

public import GeneralMultibrot.UnbrokenPeriodicRay

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParameterRayClassification GeneralMultibrot.PrecriticalFreeProfiles
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ExteriorCovering

namespace GeneralMultibrot.UnbrokenPeriodicProfile

set_option maxHeartbeats 1000000

section
variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ→ℂ} (C : GlobalChart d φ χ)
include hd C

/-- The phase avoidance of a periodic ray at an escaping parameter is uniform on
a neighborhood and a common positive aperture wedge. -/
theorem eventual_periodic_wedge_avoidance {c₀ u : ℂ} (hc₀ : c₀∉multibrotSet d) (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u) (hAllow : PhaseAllowed d φ c₀ u) :
    ∃ η>0,∀ᶠ c in 𝓝 c₀,c∉multibrotSet d ∧ PhaseAllowed d φ c u ∧
      ∀ i : ℕ,∀ w∈rayWedge η,profileCoordinate d c u i w≠φ (c,c) := by
  let G : ℂ→ℝ := fun c=>greenPotential d c c
  have hGc : Continuous G := (continuous_greenPotential d hd).comp (continuous_id.prodMk continuous_id)
  have hG (c : ℂ) : G c=(d:ℝ)*greenPotential d c 0 := by
    unfold G
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0
  have hGpos : 0<G c₀ := by rw [hG];exact mul_pos (by exact_mod_cast (show 0<d by omega)) (greenPotential_pos_of_not_mem hd hc₀)
  have hDopen : IsOpen (dynamicalDomain d) :=
    isOpen_lt ((continuous_parameterPotential d hd).comp continuous_fst) (continuous_greenPotential d hd)
  have hD0 := ActualDynamicalBoettcher.diagonal_mem_dynamicalDomain hd hc₀
  have hφc : ContinuousAt (fun c=>φ (c,c)) c₀ :=
    (C.phi_cont.continuousAt (hDopen.mem_nhds hD0)).comp (f:=fun c : ℂ=>(c,c)) (continuous_id.prodMk continuous_id).continuousAt
  let f : Fin m→ℂ × ℝ→ℂ := fun i v=>(Real.exp (G v.1):ℂ)*Complex.exp ((v.2:ℂ)*I)*u^(d^i.val)-φ (v.1,v.1)
  have hfc (i : Fin m) : ContinuousAt (f i) (c₀,0) := by
    have ha : Continuous (fun v : ℂ × ℝ=>(Real.exp (G v.1):ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hGc.comp continuous_fst))
    have hb : Continuous (fun v : ℂ × ℝ=>Complex.exp ((v.2:ℂ)*I)) := by fun_prop
    have hh : ContinuousAt (fun v : ℂ × ℝ=>φ (v.1,v.1)) (c₀,0) :=
      ContinuousAt.comp (f:=Prod.fst) (g:=fun x : ℂ=>φ (x,x)) hφc (continuous_fst.continuousAt (x:=(c₀,(0:ℝ))))
    unfold f
    exact (((ha.mul hb).mul continuous_const).continuousAt).sub hh
  have hf0 (i : Fin m) : f i (c₀,0)≠0 := by
    intro he
    apply hAllow i.val
    refine ⟨hc₀,?_⟩
    dsimp [f] at he
    simp only [zero_mul,exp_zero,mul_one,sub_eq_zero] at he
    simpa only [hG] using he.symm
  have hsmall : ∀ᶠ v : ℂ × ℝ in 𝓝 (c₀,0),∀ i : Fin m,f i v≠0 :=
    Filter.eventually_all.2 (fun i=>(hfc i).tendsto.eventually_ne (hf0 i))
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.1 hsmall
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.1 hB
  let η := δ/(G c₀+1)
  have hden : 0<G c₀+1 := by linarith
  have hη : 0<η := div_pos hδ hden
  have hGcSmall : ∀ᶠ c in 𝓝 c₀,G c<G c₀+1 :=
    hGc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith))
  refine ⟨η,hη,?_⟩
  have hExt : (multibrotSet d)ᶜ∈𝓝 c₀ := (isClosed_multibrotSet d).isOpen_compl.mem_nhds hc₀
  filter_upwards [hA,hGcSmall,hExt] with c hcA hcG hc
  have hGcp : 0<G c := by rw [hG];exact mul_pos (by exact_mod_cast (show 0<d by omega)) (greenPotential_pos_of_not_mem hd hc)
  have hcPhase : PhaseAllowed d φ c u := by
    intro i hi
    have hC0 : (c,(0:ℝ))∈A ×ˢ B := ⟨hcA,hδB (mem_ball_self hδ)⟩
    have h := hAB hC0
      (⟨i%m,Nat.mod_lt i hm⟩ : Fin m)
    apply h
    dsimp only [f]
    simp only [ofReal_zero,zero_mul,exp_zero,mul_one]
    rw [← periodic_phase_mod hd hper i,hG,hi.2,sub_self]
  refine ⟨hc,hcPhase,?_⟩
  intro i w hw he
  have hH : 0<profileHeight d c i := by unfold profileHeight;have := greenPotential_pos_of_not_mem hd hc;positivity
  have hphiDom := ActualDynamicalBoettcher.diagonal_mem_dynamicalDomain hd hc
  have hφ := C.phi_norm (c,c) hphiDom
  have hNorm := congrArg norm he
  rw [profileCoordinate,norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_exp,
    re_ofReal_mul,hφ] at hNorm
  have heRe : profileHeight d c i*w.re=G c := Real.exp_injective hNorm
  have hy : |profileHeight d c i*w.im|<δ := by
    change 0<w.re ∧ -η*w.re<w.im ∧ w.im<η*w.re at hw
    rw [abs_mul,abs_of_nonneg hH.le]
    have hiabs : |w.im|<η*w.re := abs_lt.2 ⟨by linarith [hw.2.1],hw.2.2⟩
    have hmul := mul_lt_mul_of_pos_left hiabs hH
    rw [← mul_assoc,mul_comm (profileHeight d c i) η,mul_assoc,heRe] at hmul
    have hbound := mul_lt_mul_of_pos_left hcG hη
    have heq : η*(G c₀+1)=δ := by unfold η;exact div_mul_cancel₀ _ hden.ne'
    rw [heq] at hbound
    exact hmul.trans hbound
  let y := profileHeight d c i*w.im
  have hyBall : y∈ball (0:ℝ) δ := by rw [mem_ball_zero_iff,Real.norm_eq_abs];exact hy
  have hCy : (c,y)∈A ×ˢ B := ⟨hcA,hδB hyBall⟩
  have hsmall' := hAB hCy (⟨i%m,Nat.mod_lt i hm⟩ : Fin m)
  have hϕ : ((profileHeight d c i:ℂ)*w)=(G c:ℂ)+(y:ℂ)*I := by
    apply Complex.ext
    · simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      exact heRe
    · simp [y]
  apply hsmall'
  dsimp only [f]
  rw [← periodic_phase_mod hd hper i]
  unfold profileCoordinate at he
  rw [hϕ,Complex.exp_add,← Complex.ofReal_exp] at he
  exact sub_eq_zero.mpr he

/-- A locally constructed joint finite pullback agrees with the canonical actual
physical ray through the common normalized holomorphic high germ. -/
theorem joint_profile_agrees_actual_ray {c u : ℂ} (hc : c∉multibrotSet d) (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u) (hAllowed : PhaseAllowed d φ c u)
    {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D) (hD1 : (1:ℂ)∈D)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F D)
    (hEq : EqOn F (profile d χ c u 0) (D∩profileHigh d c 0))
    {t : ℝ} (ht : 0<t) (hDom : ((t/profileHeight d c 0:ℝ):ℂ)∈D) :
    actualPeriodicRay d χ c u m t=F ((t/profileHeight d c 0:ℝ):ℂ) := by
  obtain ⟨B⟩ := exists_escapingWedgeData hd C hc hu hm hper hAllowed
  rw [escaping_ray_eq_wedge hd hc B ht]
  have hB1 : (1:ℂ)∈rayWedge B.η := by simpa using rayWedge_real B.ηpos (by norm_num : 0<(1:ℝ))
  have hHigh1 : (1:ℂ)∈profileHigh d c 0 := by
    change greenPotential d c 0<profileHeight d c 0*(1:ℂ).re
    have hcG := greenPotential_pos_of_not_mem hd hc
    rw [profileHeight,zero_add,pow_one,one_re,mul_one]
    exact lt_mul_of_one_lt_left hcG (by exact_mod_cast (show 1<d by omega))
  have he : B.R=ᶠ[𝓝 (1:ℂ)] F := by
    filter_upwards [(rayWedge_open B.η).mem_nhds hB1,hDo.mem_nhds hD1,(profileHigh_open d c 0).mem_nhds hHigh1]
      with w hw hw' hh
    exact (B.agree ⟨hw,hh⟩).trans (hEq ⟨hw',hh⟩).symm
  have hOpen := (rayWedge_open B.η).inter hDo
  exact ((B.holo.mono inter_subset_left).analyticOnNhd hOpen).eqOn_of_preconnected_of_eventuallyEq
    ((hF.mono inter_subset_right).analyticOnNhd hOpen) ((rayWedge_convex B.η).inter hDc).isPreconnected
    ⟨hB1,hD1⟩ he ⟨rayWedge_real B.ηpos (div_pos ht (height_pos_of_escape hd hc)),hDom⟩

/-- Joint physical ray continuity at every positive height for an escaping parameter
away from the finite phase orbit. -/
theorem actualPeriodicRay_continuousAt_escape {c₀ u : ℂ} (hc₀ : c₀∉multibrotSet d) (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u) (hAllow : PhaseAllowed d φ c₀ u)
    {t₀ : ℝ} (ht₀ : 0<t₀) :
    ContinuousAt (fun v : ℂ × ℝ=>actualPeriodicRay d χ v.1 u m v.2) (c₀,t₀) := by
  obtain ⟨η,hη,hnear⟩ := eventual_periodic_wedge_avoidance hd C hc₀ hu hm hper hAllow
  obtain ⟨A,hA,hAo,hA0⟩ := _root_.eventually_nhds_iff.mp hnear
  let w₀ : ℂ := ((t₀/profileHeight d c₀ 0:ℝ):ℂ)
  have hw0 : w₀∈rayWedge η := rayWedge_real hη (div_pos ht₀ (height_pos_of_escape hd hc₀))
  obtain ⟨k,hk⟩ := exists_rayWedgeCut hd hw0
  let D := rayWedgeCut d η k
  have hTop (c : ℂ) (hc : c∈A) : D⊆profileHigh d c (0+k) := by
    intro w hw
    change greenPotential d c 0<profileHeight d c (0+k)*w.re
    have hcG := greenPotential_pos_of_not_mem hd (hA c hc).1
    have hdpos : (0:ℝ)<(d:ℝ)^(k+1) := by positivity
    have hv := (div_lt_iff₀ hdpos).1 hw.2
    simp only [profileHeight,zero_add]
    nlinarith [mul_lt_mul_of_pos_right hv hcG]
  obtain ⟨F,hF,hFh,hG,hEq,_⟩ := exists_joint_extended_profile hd C
    (fun c hc=>(hA c hc).1) (rayWedgeCut_open d η k) (rayWedgeCut_convex d η k)
    (rayWedgeCut_one hd hη k) hu 0 k hTop (fun c hc i _ _ w hw=>(hA c hc).2.2 i w hw.1)
  let J : ℂ × ℝ→ℂ × ℂ := fun v=>(v.1,((v.2/profileHeight d v.1 0:ℝ):ℂ))
  have hHcont : Continuous (profileHeight d · 0) := by unfold profileHeight;exact continuous_const.mul (continuous_parameterPotential d hd)
  have hJ : ContinuousAt J (c₀,t₀) :=
    continuous_fst.continuousAt.prodMk (Complex.continuous_ofReal.continuousAt.comp
      (continuous_snd.continuousAt.div (hHcont.continuousAt.comp continuous_fst.continuousAt)
        (height_pos_of_escape hd hc₀).ne'))
  have hJD : J (c₀,t₀)∈A ×ˢ D := ⟨hA0,hk⟩
  have hOpen : IsOpen (A ×ˢ D) := hAo.prod (rayWedgeCut_open d η k)
  have hcomp : ContinuousAt (F ∘ J) (c₀,t₀) := (hF.continuousAt (hOpen.mem_nhds hJD)).comp hJ
  have he : (fun v : ℂ × ℝ=>actualPeriodicRay d χ v.1 u m v.2)=ᶠ[𝓝 (c₀,t₀)] F ∘ J := by
    have hJD' := hJ.preimage_mem_nhds (hOpen.mem_nhds hJD)
    have hpos : ∀ᶠ v : ℂ × ℝ in 𝓝 (c₀,t₀),0<v.2 :=
      continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht₀)
    filter_upwards [hJD',hpos] with v hv hvt
    have hv' : J v∈A ×ˢ D := hv
    change actualPeriodicRay d χ v.1 u m v.2=F (v.1,((v.2/profileHeight d v.1 0:ℝ):ℂ))
    exact joint_profile_agrees_actual_ray hd C (hA _ hv'.1).1 hu hm hper (hA _ hv'.1).2.1
      (rayWedgeCut_open d η k) (rayWedgeCut_convex d η k) (rayWedgeCut_one hd hη k)
      (hFh _ hv'.1) (hEq _ hv'.1) hvt hv'.2
  exact hcomp.congr_of_eventuallyEq he

end
end GeneralMultibrot.UnbrokenPeriodicProfile
