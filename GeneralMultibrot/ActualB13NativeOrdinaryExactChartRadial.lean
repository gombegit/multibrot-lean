/- Exact lift of the literal Side physical chart radial using
the SAME native oldLift at a fixed absolute integer. The varying
strip height is logarithmic, rather than mistakenly linearizing
the physical radius. Source-only. -/
module
public import GeneralMultibrot.ActualB13PhysicalOmegaStep
public import GeneralMultibrot.ActualPhaseAB10MarkedStripData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻" => ball (0:ℂ) 1
local notation "I₁" => Icc (0:ℝ) 1
set_option maxHeartbeats 3000000

theorem actual_native_ordinary_exact_chart_radial
    {Φ L:ℂ→ℂ}{θ h₀ h₁:ℝ}(hh₀:0<h₀)(h01:h₀≤h₁)(hh₁:h₁<θ)
    (hLd:ContinuousOn L (S θ))(hLm:MapsTo L (S θ) 𝔻)
    (χ:ℂ≃ₜℂ)(k:ℤ)
    (hChart:∀u∈Icc h₀ h₁,
      χ (Φ (L ((k:ℂ)+(u:ℂ)*I)))=(Real.exp (2*π*(u-h₁)):ℂ)):
    let Λ:=Real.exp (2*π*(h₁-h₀))
    ∃rad:ℝ→ℂ,FullPath 𝔻 (L ((k:ℂ)+(h₁:ℂ)*I)) (L ((k:ℂ)+(h₀:ℂ)*I)) rad∧
      EqOn (Φ∘rad) (physicalChartRadial χ Λ) I₁:=by
  intro Λ
  have hΛ:1≤Λ:=Real.one_le_exp_iff.2 (mul_nonneg (by positivity) (sub_nonneg.2 h01))
  have hΛp:0<Λ:=zero_lt_one.trans_le hΛ
  let v:ℝ→ℝ:=fun t=>1-t*(1-1/Λ)
  let u:ℝ→ℝ:=fun t=>h₁+Real.log (v t)/(2*π)
  let z:ℝ→ℂ:=fun t=>(k:ℂ)+(u t:ℂ)*I
  have hv(t:ℝ)(ht:t∈I₁):1/Λ≤v t∧v t≤1:=by
    have hL:0≤1-1/Λ:=sub_nonneg.2 ((div_le_one hΛp).2 hΛ)
    constructor
    · dsimp[v];nlinarith[mul_nonneg (sub_nonneg.2 ht.2) hL]
    · dsimp[v];nlinarith[mul_nonneg ht.1 hL]
  have hvp(t:ℝ)(ht:t∈I₁):0<v t:=(one_div_pos.2 hΛp).trans_le (hv t ht).1
  have hInv:1/Λ=Real.exp (2*π*(h₀-h₁)):=by
    dsimp[Λ]
    rw[one_div,←Real.exp_neg]
    congr 1
    ring
  have hu(t:ℝ)(ht:t∈I₁):u t∈Icc h₀ h₁:=by
    have hL:=Real.log_le_log (one_div_pos.2 hΛp) (hv t ht).1
    rw[hInv,Real.log_exp] at hL
    have hU:=Real.log_le_log (hvp t ht) (hv t ht).2
    rw[Real.log_one] at hU
    have hπ:0<2*π:=by positivity
    constructor
    · change h₀≤h₁+Real.log (v t)/(2*π)
      have HH: h₀-h₁≤Real.log (v t)/(2*π):=(le_div_iff₀ hπ).2 (by nlinarith)
      linarith
    · change h₁+Real.log (v t)/(2*π)≤h₁
      have HH:Real.log (v t)/(2*π)≤0:=div_nonpos_of_nonpos_of_nonneg hU hπ.le
      linarith
  have hu1:u 0=h₁:=by simp[u,v]
  have hu0:u 1=h₀:=by
    have hv1:v 1=1/Λ:=by dsimp[v];ring
    rw[show u 1=h₁+Real.log (v 1)/(2*π) from rfl,hv1,hInv,Real.log_exp]
    field_simp [Real.pi_ne_zero] <;> ring
  have hz:MapsTo z I₁ (S θ):=by
    intro t ht
    have hi:(z t).im=u t:=by simp[z]
    change 0<(z t).im∧(z t).im<θ
    rw[hi]
    exact ⟨hh₀.trans_le (hu t ht).1,(hu t ht).2.trans_lt hh₁⟩
  have hvc:Continuous v:=by dsimp[v];fun_prop
  have huc:ContinuousOn u I₁:=by
    have H:ContinuousOn (fun t=>Real.log (v t)) I₁:=
      hvc.continuousOn.log (fun t ht=>(hvp t ht).ne')
    exact continuousOn_const.add (H.div_const _)
  have hzc:ContinuousOn z I₁:=by
    exact continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn huc).mul continuousOn_const)
  have hh(t:ℝ)(ht:t∈I₁):Real.exp (2*π*(u t-h₁))=v t:=by
    have hπ:(2*π:ℝ)≠0:=by positivity
    rw[show 2*π*(u t-h₁)=Real.log (v t) by dsimp[u];field_simp [Real.pi_ne_zero] <;> ring,
      Real.exp_log (hvp t ht)]
  refine ⟨L∘z,⟨hLd.comp hzc hz,hLm.comp hz,?_,?_⟩,?_⟩
  · simp[Function.comp_apply,z,hu1]
  · simp[Function.comp_apply,z,hu0]
  · intro t ht
    apply χ.injective
    change χ (Φ (L (z t)))=χ (χ.symm ((v t:ℝ):ℂ))
    rw[χ.apply_symm_apply,hChart _ (hu t ht),hh _ ht]

end GeneralMultibrot.ActualNormalizedFilledEnd
