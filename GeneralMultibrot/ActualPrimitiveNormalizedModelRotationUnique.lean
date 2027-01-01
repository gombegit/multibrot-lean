/- Two affine-equivalent normalized unicritical models that preserve
the actual invariant external access (normalized ray phase 1) have
equal parameters. This is the elementary last step of the standard
marked straightening uniqueness theorem; affine equivalence itself
must come from hybrid-straightening uniqueness, not from this lemma. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedExternalMark
public import GeneralMultibrot.CanonicalNoncutUniqueAccess
public import GeneralMultibrot.ActualCanonicalExteriorPair
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualBetaNoncut GeneralMultibrot.ActualAKLSModelRotation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle)
namespace GeneralMultibrot.ActualPrimitiveNormalizedModelRotationUnique
set_option maxHeartbeats 2500000

theorem ordinary_parameter_from_log_landing {d:ℕ}(hd:2≤d){c b u:ℂ}
    (h:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 b)):
    Tendsto (fun t:ℝ=>globalChi d hd c (((1+t:ℝ):ℂ)*u)) (𝓝[>]0) (𝓝 b):=by
  have hAdd:Tendsto (fun t:ℝ=>1+t) (𝓝[>]0) (𝓝 1):=by
    simpa using tendsto_const_nhds.add
      (show Tendsto (id:ℝ→ℝ) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  have hLog:Tendsto (fun t:ℝ=>Real.log (1+t)) (𝓝[>]0) (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · simpa only[Real.log_one,Function.comp_def] using (Real.continuousAt_log (by norm_num:(1:ℝ)≠0)).tendsto.comp hAdd
    · filter_upwards[self_mem_nhdsWithin] with t ht
      exact Real.log_pos (by linarith[show 0<t from ht])
  apply (h.comp hLog).congr'
  filter_upwards[self_mem_nhdsWithin] with t ht
  simp only[Function.comp_apply,rayPt,Real.exp_log (show 0 < 1+t by linarith[show 0<t from ht])]

/-- The actual normalized ray landing is noncut, so a second landed
radial angle at this point cannot differ from the normalized phase. -/
theorem actual_normalized_model_fixed_access_unique {d:ℕ}(hd:2≤d)
    {c b u:ℂ}(hc:c∈multibrotSet d)(hu:‖u‖=1)
    (h1:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c 1) (𝓝[>]0) (𝓝 b))
    (hU:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 b)):
    u=1:=by
  have hA:(0:ℝ)∈landingAngles d hd c b:=by simpa[landingAngles,phaseAngle] using h1
  have hAP:(phaseAngle 0)^d=phaseAngle 0:=by simp[phaseAngle]
  have hNC: IsPreconnected (filledJuliaSet d c\{b}):=(actual_beta_noncut hd hc hA hAP).isPreconnected
  have hb:b∈filledJuliaSet d c:=(isClosed_filledJuliaSet hd c).closure_eq ▸
    (landing_mem_boundary hd (globalChart d hd) hc (norm_one:‖(1:ℂ)‖=1) h1).1
  exact actual_noncut_radial_access_unique (actual_global_exterior_pair hd hc)
    (isCompact_filledJuliaSet hd c) hb hNC hu norm_one
    (ordinary_parameter_from_log_landing hd hU) (ordinary_parameter_from_log_landing hd h1)

theorem actual_affine_equivalent_normalized_mark_models_equal {d:ℕ}(hd:2≤d)
    {a b ω:ℂ}(ha:a∈multibrotSet d)(hω:ω^(d-1)=1)
    (h1:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a 1) (𝓝[>]0) (𝓝 b))
    (h2:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (ω*a) 1) (𝓝[>]0) (𝓝 (ω*b))):
    ω=1∧ω*a=a:=by
  have hωN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have ha':ω*a∈multibrotSet d:=(mem_multibrotSet_rotation_iff hd hω a).2 ha
  have hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (ω*a) ω) (𝓝[>]0) (𝓝 (ω*b)):=by
    apply (h1.const_mul ω).congr'
    filter_upwards[self_mem_nhdsWithin] with t ht
    have he:=actual_model_ray_rotation hd hω ha (norm_one:‖(1:ℂ)‖=1) (show 0<t from ht)
    simpa only[mul_one] using he.symm
  have he:=actual_normalized_model_fixed_access_unique hd ha' hωN h2 hLand
  exact ⟨he,by rw[he,one_mul]⟩

end GeneralMultibrot.ActualPrimitiveNormalizedModelRotationUnique
