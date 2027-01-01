/- Construct literal closed physical reference path from any actual
landed external ray, with its exact depth rescaling. -/
module
public import GeneralMultibrot.SatelliteActualReferencePath
public import GeneralMultibrot.ActualRootRayLogHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real unitInterval
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.SatelliteActualReferencePath GeneralMultibrot.PrimitiveHullInversion
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1500000

theorem actual_reference_ray_exists {d:ℕ}(hd:2≤d){c x:ℂ}(hc:c∈multibrotSet d){θ:ℝ}
    (hLand:θ∈landingAngles d hd c x)(s:ℝ):
    ∃ R:Path x (dynamicalDepthPoint d hd c θ s),
      (∀t:unitInterval,0<t→R t=dynamicalDepthPoint d hd c θ (s-Real.log t/Real.log d)) ∧
      ∀t:unitInterval,0<t→R t=logRay d hd c (actualRayLog (phaseAngle θ) ((d:ℝ)^(-s)*t)):=by
  let h:ℝ:=(d:ℝ)^(-s)
  have hh:0<h:=Real.rpow_pos_of_pos (by exact_mod_cast (show 0<d by omega)) _
  let f:ℝ→ℂ:=fun t=>rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ) (h*t)
  let g:ℝ→ℂ:=fun t=>if 0<t then f t else x
  have hf:ContinuousOn f (Ioi 0):=
    (continuousOn_ray hd (globalChart d hd) hc (norm_phaseAngle θ)).comp (by fun_prop) fun t ht=>mul_pos hh ht
  have hLin:Tendsto (fun t:ℝ=>h*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have ht:Continuous (fun t:ℝ=>h*t):=by fun_prop
      simpa using (ht.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hh ht
  have hF:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x):=hLand.comp hLin
  have hg0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 x):=hF.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (if_pos ht).symm)
  have hg:ContinuousOn g (Icc 0 1):=by
    intro t ht
    rcases ht.1.eq_or_lt with he|he
    · have h0:t=0:=he.symm
      subst t
      have hG0:g 0=x:=if_neg (by norm_num)
      have ht1:ContinuousWithinAt g (Ioc 0 1) 0:=by
        rw [ContinuousWithinAt,hG0]
        exact hg0.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
      have ht2:ContinuousWithinAt g ({0}:Set ℝ) 0:=continuousWithinAt_singleton
      have hUnion:Ioc (0:ℝ) 1∪{0}=Icc 0 1:=by
        ext xx
        simp only [mem_union,mem_Ioc,mem_singleton_iff,mem_Icc]
        constructor
        · rintro (⟨a,b⟩|rfl);exact ⟨a.le,b⟩
          norm_num
        · intro h
          rcases h.1.eq_or_lt with h0|h0
          · exact Or.inr h0.symm
          · exact Or.inl ⟨h0,h.2⟩
      rw [←hUnion]
      exact ht1.union ht2
    · have hG:ContinuousWithinAt g (Ioi 0) t:=(hf.congr fun q hq=>if_pos hq) t he
      exact hG.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds he))
  have hExp(r:ℝ):exp (stripComplex (r,θ))=(Real.exp r:ℂ)*phaseAngle θ:=by
    have he:stripComplex (r,θ)=(r:ℂ)+((2*Real.pi*θ:ℝ):ℂ)*Complex.I:=by
      apply Complex.ext <;> simp [stripComplex]
    rw [he,exp_add,←Complex.ofReal_exp]
    rfl
  let R:Path x (dynamicalDepthPoint d hd c θ s):=
    ⟨⟨fun t:unitInterval=>g t,hg.comp_continuous continuous_subtype_val (fun t=>t.2)⟩,by simp [g],by
      change g 1=_
      simp [g,f,h,dynamicalDepthPoint,logRay,rayPt,hExp]⟩
  refine ⟨R,?_,?_⟩
  · intro t ht
    change g t=_
    have htR:0<(t:ℝ):=ht
    simp only [g,if_pos htR]
    change rayPt _ _ _ (h*t)=dynamicalDepthPoint d hd c θ (s-Real.log t/Real.log d)
    rw [dynamicalDepthPoint,depth_height_mul hd ht,logRay,hExp]
    rfl
  · intro t ht
    change g t=_
    have htR:0<(t:ℝ):=ht
    simp only [g,if_pos htR]
    exact actual_rayPt_logRay hd (norm_phaseAngle θ) c _
end GeneralMultibrot.ActualMotionQuasisymmetry
