/- Actual marked inverse-composition self-map of the universal disk,
lifting ι∘g⁻¹ on the genuine filled pair. A uniform physical density
inequality on every projected target middle point yields the exact
strict derivative contraction of this single global self-map. The
two physical projections are kept separately. -/
module
public import GeneralMultibrot.ActualFilledCoverCoreContraction
public import GeneralMultibrot.ActualThickCoreHyperbolicNear
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalHyperbolic
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_filled_inverse_composition {U T S M:Set ℂ}{g f P Q:ℂ→ℂ}
    (hU:IsOpen U)(hT:IsOpen T)(hS:IsOpen S)(hUT:U⊆T)
    (C:UnboundedCuspTheory.Cov g U S)(hg:MapsTo g U S)
    (hfd:DifferentiableOn ℂ f T)(hfm:MapsTo f T S)
    (hP:Univ S P)(hQ:Univ T Q){a b:ℂ}(ha:a∈S)(hb:b∈U)
    (haP:P 0=a)(hbQ:Q 0=b)(hgb:g b=a)(hfb:f b=a)
    {k:ℝ}(hk:0≤k)
    (hCon:∀x∈U,g x∈M→∀{Q':ℂ→ℂ},Univ T Q'→Q' 0=x→
      lam S (f x)*‖deriv f x‖≤k*‖deriv g x‖*lam S (g x)):
    ∃L G:ℂ→ℂ,DifferentiableOn ℂ L (ball 0 1)∧MapsTo L (ball 0 1) U∧L 0=b∧
      DifferentiableOn ℂ G (ball 0 1)∧MapsTo G (ball 0 1) (ball 0 1)∧G 0=0∧
      (∀z∈ball (0:ℂ) 1,g (L z)=P z)∧(∀z∈ball (0:ℂ) 1,P (G z)=f (L z))∧
      (∀z∈ball (0:ℂ) 1,P z∈M→
        ‖deriv G z‖*(1-‖z‖^2)≤k*(1-‖G z‖^2)):=by
  obtain ⟨L,Ld,Lm,Lg,L0⟩:=C.lift isOpen_ball (convex_ball (0:ℂ) 1)
    hP.diff hP.maps h00 hb (hgb.trans haP.symm)
  have hLT:MapsTo L (ball (0:ℂ) 1) T:=Lm.mono_right hUT
  obtain ⟨V,Vd,Vm,Ve,V0⟩:=hQ.lift L Ld hLT 0 h00 0 h00 (hbQ.trans L0.symm)
  have hfd':DifferentiableOn ℂ (f ∘ L) (ball (0:ℂ) 1):=hfd.comp Ld hLT
  have hfm':MapsTo (f ∘ L) (ball (0:ℂ) 1) S:=hfm.comp hLT
  obtain ⟨G,Gd,Gm,Ge,G0⟩:=hP.lift (f ∘ L) hfd' hfm' 0 h00 0 h00 (by rw [Function.comp_apply,L0,hfb,haP])
  refine ⟨L,G,Ld,Lm,L0,Gd,Gm,G0,Lg,Ge,?_⟩
  intro z hz hzM
  have hVz:=Vm hz
  let Q':ℂ→ℂ:=fun w=>Q (UnboundedCuspTheory.mob (V z) w)
  have hQuniv:UnboundedCuspTheory.Univ T Q:=⟨hQ.diff,hQ.maps,hQ.deriv_ne,hQ.lift⟩
  have hQ'u:=UnboundedDiskMetric.univ_mob hQuniv (mem_ball_zero_iff.1 hVz)
  have hQ':Univ T Q':=⟨hQ'u.diff,hQ'u.maps,hQ'u.deriv_ne,hQ'u.lift⟩
  have hQ'0:Q' 0=L z:=by
    dsimp[Q']
    rw [show UnboundedCuspTheory.mob (V z) 0=V z by simp [UnboundedCuspTheory.mob],Ve z hz]
  have hC:=hCon _ (Lm hz) ((Lg z hz).symm ▸ hzM) hQ' hQ'0
  have hgD:HasDerivAt (fun w=>g (L w)) (deriv g (L z)*deriv L z) z:=
    ((C.diff.differentiableAt (hU.mem_nhds (Lm hz))).hasDerivAt).comp z
      ((Ld.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
  have hfD:HasDerivAt (fun w=>f (L w)) (deriv f (L z)*deriv L z) z:=
    ((hfd.differentiableAt (hT.mem_nhds (hLT hz))).hasDerivAt).comp z
      ((Ld.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
  have hPGD:HasDerivAt (fun w=>P (G w)) (deriv P (G z)*deriv G z) z:=
    ((hP.diff.differentiableAt (isOpen_ball.mem_nhds (Gm hz))).hasDerivAt).comp z
      ((Gd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
  have hgEq:(fun w=>g (L w))=ᶠ[𝓝 z]P:=Filter.mem_of_superset (isOpen_ball.mem_nhds hz) Lg
  have hfEq:(fun w=>P (G w))=ᶠ[𝓝 z](fun w=>f (L w)):=Filter.mem_of_superset (isOpen_ball.mem_nhds hz) Ge
  have hPg:‖deriv P z‖=‖deriv g (L z)‖*‖deriv L z‖:=by
    rw [←hgEq.deriv_eq,hgD.deriv,norm_mul]
  have hPf:‖deriv P (G z)‖*‖deriv G z‖=‖deriv f (L z)‖*‖deriv L z‖:=by
    rw [←norm_mul,←norm_mul,←hPGD.deriv,hfEq.deriv_eq,hfD.deriv]
  have hMul:=mul_le_mul_of_nonneg_right hC (norm_nonneg (deriv L z))
  have hAux:(lam S (P (G z))*‖deriv P (G z)‖)*‖deriv G z‖≤
      k*(lam S (P z)*‖deriv P z‖):=by
    rw [Lg z hz] at hMul
    have hGe:P (G z)=f (L z):=Ge z hz
    calc
      _=lam S (f (L z))*(‖deriv P (G z)‖*‖deriv G z‖):=by rw [hGe];ring
      _=lam S (f (L z))*(‖deriv f (L z)‖*‖deriv L z‖):=by rw [hPf]
      _=(lam S (f (L z))*‖deriv f (L z)‖)*‖deriv L z‖:=by ring
      _≤_:=hMul
      _=k*(lam S (P z)*‖deriv P z‖):=by rw [hPg];ring
  rw [hP.lam_mul hS (Gm hz),hP.lam_mul hS hz] at hAux
  have hzPos:0<1-‖z‖^2:=by nlinarith [norm_nonneg z,mem_ball_zero_iff.1 hz]
  have hGPos:0<1-‖G z‖^2:=by nlinarith [norm_nonneg (G z),mem_ball_zero_iff.1 (Gm hz)]
  have hI:‖deriv G z‖/(1-‖G z‖^2)≤k/(1-‖z‖^2):=by
    have h:=div_le_div_of_nonneg_right hAux (show (0:ℝ)≤2 by norm_num)
    convert h using 1 <;> ring
  exact (div_le_div_iff₀ hGPos hzPos).1 hI

end GeneralMultibrot.ActualNormalizedFilledEnd
