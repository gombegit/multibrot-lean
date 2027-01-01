/- Coherent prescribe-all-gates reference packet. Retain an
actual deepest lift of the entire current reference; one
ordinary inverse step is its literal forward image by the
remaining iterate. Extend the small cap and the deepest cap
by corresponding exact external rays at their scaled
Green heights. Their affine parametrizations commute exactly
with the polynomial, so repeated prescribed steps use the
SAME partial-gate branch rather than independent lifts.
Recovered source pending fresh verification. -/
module
public import GeneralMultibrot.ActualRayStripPullback
public import GeneralMultibrot.ActualALPartialGateExtension

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.LittleReturnGeometry
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000

theorem actual_AL_linear_physical_ray_path {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {a b:ℝ}(ha:0<a)(hab:a≤b)(θ:ℝ):
    ∃ρ:Path (physicalStrip hd c (a,θ)) (physicalStrip hd c (b,θ)),
      ∀t:I,ρ t=physicalStrip hd c (a+(b-a)*(t:ℝ),θ):=by
  let s:I→ℝ×ℝ:=fun t=>(a+(b-a)*(t:ℝ),θ)
  have hs(t:I):0<(s t).1:=by dsimp[s];linarith[mul_nonneg (sub_nonneg.mpr hab) t.2.1]
  let ρ₀:C(I,ℂ):=⟨physicalStrip hd c∘s,(continuousOn_physicalStrip hd hc).comp_continuous
    (by dsimp[s];fun_prop) hs⟩
  exact ⟨⟨ρ₀,by simp [ρ₀,s],by simp [ρ₀,s]⟩,fun t=>rfl⟩

theorem actual_AL_prescribed_reference_packet_step {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H)(m:ℕ)(θ:ℝ){y p q:ℂ}
    (γ:Path p q)(β:Path y (physicalStrip hd c (H/(d:ℝ)^(m+1),θ)))
    (hβ:∀t:I,(criticalIter d c)^[m+1] (β t)=γ t):
    ∃R:Path ((criticalIter d c)^[m] y) (physicalStrip hd c (H/(d:ℝ),(d:ℝ)^m*θ)),
      ∃ρ:Path (physicalStrip hd c (H/(d:ℝ),(d:ℝ)^m*θ)) (physicalStrip hd c (H,(d:ℝ)^m*θ)),
      ∃β':Path y (physicalStrip hd c (H/(d:ℝ)^m,θ)),
      (∀t:I,R t=(criticalIter d c)^[m] (β t))∧
      (∀t:I,criticalIter d c (R t)=γ t)∧
      (∀t:I,ρ t=physicalStrip hd c (H/(d:ℝ)+(H-H/(d:ℝ))*(t:ℝ),(d:ℝ)^m*θ))∧
      (∀t:I,(criticalIter d c)^[m] (β' t)=(R.trans ρ) t):=by
  let f:=criticalIter d c
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hd0:0<(d:ℝ):=by linarith
  have hdN:(d:ℝ)≠0:=ne_of_gt hd0
  have hPow:0<(d:ℝ)^m:=pow_pos hd0 _
  let a:=H/(d:ℝ)^(m+1)
  let b:=H/(d:ℝ)^m
  have ha:0<a:=div_pos hH (pow_pos hd0 _)
  have hb:0<b:=div_pos hH hPow
  have hDa:(d:ℝ)^m*a=H/(d:ℝ):=by
    dsimp[a];rw[pow_succ];field_simp <;> ring
  have hDb:(d:ℝ)^m*b=H:=by dsimp[b];field_simp
  have hab:a<b:=by
    have hlt:H/(d:ℝ)<H:=div_lt_self hH hdR
    rw [←hDa,←hDb] at hlt
    by_contra h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt h) hPow.le)) hlt
  let R₀:=β.map (return_continuous d c m)
  have hEnd:f^[m] (physicalStrip hd c (a,θ))=physicalStrip hd c (H/(d:ℝ),(d:ℝ)^m*θ):=by
    rw [physicalStrip_iterate hd hc ha,hDa]
  let R:Path (f^[m] y) (physicalStrip hd c (H/(d:ℝ),(d:ℝ)^m*θ)):=R₀.cast rfl hEnd.symm
  obtain ⟨ρ,hρ⟩:=actual_AL_linear_physical_ray_path hd hc (div_pos hH hd0) (div_lt_self hH hdR).le ((d:ℝ)^m*θ)
  obtain ⟨v,hv⟩:=actual_AL_linear_physical_ray_path hd hc ha hab.le θ
  let β':Path y (physicalStrip hd c (b,θ)):=β.trans v
  have hRay:∀t:I,f^[m] (v t)=ρ t:=by
    intro t
    rw [hv,hρ,physicalStrip_iterate hd hc (by change 0<a+(b-a)*(t:ℝ);linarith[mul_nonneg (sub_nonneg.mpr hab.le) t.2.1])]
    apply congrArg (physicalStrip hd c)
    apply Prod.ext
    · change (d:ℝ)^m*(a+(b-a)*(t:ℝ))=H/(d:ℝ)+(H-H/(d:ℝ))*(t:ℝ)
      calc
        _=(d:ℝ)^m*a+((d:ℝ)^m*b-(d:ℝ)^m*a)*(t:ℝ):=by ring
        _=_:=by rw[hDa,hDb]
    · rfl
  refine ⟨R,ρ,β',fun t=>rfl,?_,hρ,?_⟩
  · intro t
    change f (f^[m] (β t))=γ t
    calc
      f (f^[m] (β t)) = f^[m+1] (β t) := (iterate_succ_apply' f m (β t)).symm
      _ = γ t := hβ t
  · intro t
    change f^[m] ((β.trans v) t)=(R.trans ρ) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs with ht
    · rfl
    · exact hRay _

end GeneralMultibrot.ActualALMeasuredSelection
