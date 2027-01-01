/- SPDX-License-Identifier: Apache-2.0
Genuine ray landing and critical Fatou boundary membership transfer
inside an actual degree-d hyperbolic component, by the previously
verified actual marked high-ray holomorphic motion and its extension
to the true filled set. No boundary dynamics is substituted. -/
module
public import GeneralMultibrot.ActualCriticalPrefixBasinMotion
public import GeneralMultibrot.ActualLogRayDepth
public import GeneralMultibrot.DynamicalRays

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.SatelliteRayBoundaryMotion
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

/-- The actual boundary membership of the landing of a fixed external
ray phase is invariant between any two genuine disk parameters. -/
theorem actual_boundary_ray_motion {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d n) (A : HyperbolicMultiplierChart d n c)
    {ζ₀ ζ₁ : ℂ} (hζ₀ : ζ₀∈ball (0:ℂ) 1) (hζ₁ : ζ₁∈ball (0:ℂ) 1) {u x₀ x₁ : ℂ}
    (hu : ‖u‖=1)
    (hL₀ : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ ζ₀) u) (𝓝[>] (0:ℝ)) (𝓝 x₀))
    (hL₁ : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ ζ₁) u) (𝓝[>] (0:ℝ)) (𝓝 x₁)) :
    x₀∈frontier (fatouComponent d (A.ψ ζ₀) 0) ↔ x₁∈frontier (fatouComponent d (A.ψ ζ₁) 0) := by
  obtain ⟨M,B,hMarks,hRay,hD⟩:=actual_critical_prefix_basin_motion hd hc A
  let U:=fatouComponent d A.center 0
  let U₀:=fatouComponent d (A.ψ ζ₀) 0
  let U₁:=fatouComponent d (A.ψ ζ₁) 0
  let H : ℂ≃ₜℂ:=(M.H ζ₀).symm.trans (M.H ζ₁)
  have hImg₀ : M.H ζ₀ '' U=U₀:=(hD ζ₀ hζ₀).1
  have hImg₁ : M.H ζ₁ '' U=U₁:=(hD ζ₁ hζ₁).1
  have hImg : H '' U₀=U₁ := by
    rw [←hImg₀,←hImg₁]
    ext z
    constructor
    · rintro ⟨y,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,by simp [H]⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨M.H ζ₀ w,⟨w,hw,rfl⟩,by simp [H]⟩
  have hFront : H '' frontier U₀=frontier U₁:=by rw [H.image_frontier,hImg]
  have huExp : exp ((arg u:ℂ)*I)=u := by
    have h := norm_mul_exp_arg_mul_I u
    rwa [hu,ofReal_one,one_mul] at h
  have hLog (a : ℂ) (t : ℝ) : logRay d hd a ((t:ℂ)+(arg u:ℂ)*I)=
      rayPt (fun p=>globalChi d hd p.1 p.2) a u t := by
    unfold logRay rayPt
    rw [Complex.exp_add,←Complex.ofReal_exp,huExp]
  have hEq (t : ℝ) (ht : 0<t) :
      H (rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ ζ₀) u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ ζ₁) u t := by
    let w:ℂ:=(t:ℂ)+(arg u:ℂ)*I
    have hw : 0<w.re:=by simpa [w,mul_re,add_re] using ht
    have hr₀:=hRay ζ₀ hζ₀ w hw
    have hr₁:=hRay ζ₁ hζ₁ w hw
    rw [hLog A.center t,hLog (A.ψ ζ₀) t] at hr₀
    rw [hLog A.center t,hLog (A.ψ ζ₁) t] at hr₁
    change M.H ζ₁ ((M.H ζ₀).symm (rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ ζ₀) u t))=_
    rw [←hr₀,(M.H ζ₀).symm_apply_apply,hr₁]
  have hLim := H.continuous.continuousAt.tendsto.comp hL₀
  have hLim' : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ ζ₁) u) (𝓝[>] (0:ℝ)) (𝓝 (H x₀)) := by
    apply hLim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hEq t ht
  have he := tendsto_nhds_unique hLim' hL₁
  change x₀∈frontier U₀ ↔ x₁∈frontier U₁
  rw [←he,←hFront]
  exact ⟨fun hz=>mem_image_of_mem H hz,fun hz=>by
    obtain ⟨y,hy,hye⟩:=hz
    rwa [H.injective hye] at hy⟩

end
end GeneralMultibrot.SatelliteRayBoundaryMotion
