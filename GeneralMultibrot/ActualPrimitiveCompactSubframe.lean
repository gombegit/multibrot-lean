/- Shrink a true recovered return frame by internally scaled conformal
coordinates; the new source closure is strictly within the old open
holomorphic source and its filled set is literally unchanged. -/
module
public import GeneralMultibrot.ActualPrimitiveFramedLimits
public import GeneralMultibrot.ActualReturnAnalyticCollars
public import GeneralMultibrot.ActualPrimitiveFrameFilledTrapIdentity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveFramedLimits
open GeneralMultibrot.ActualReturnAnalyticCollars
open GeneralMultibrot.ActualPrimitiveFrameFilledTrapIdentity
namespace GeneralMultibrot.ActualPrimitiveCompactSubframe
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_scaled_subdisk_image {r:ℝ}(hr:0<r):
    (fun w:ℂ=>(r:ℂ)*w) ''ball (0:ℂ) 1=ball (0:ℂ) r:=by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw[mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw) hr
  · intro hz
    have hNZ:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
    refine ⟨z/(r:ℂ),?_,?_⟩
    · rw[mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
      exact (div_lt_one hr).2 (mem_ball_zero_iff.1 hz)
    · field_simp

theorem actual_compact_subframe
    {d:ℕ}(hd:0<d){G:ℂ→ℂ}(L:Frame d G)
    {r₀ ρ s:ℝ}(hr₀:0≤r₀)(hrs:r₀<s)(hs:s<1)
    (hρ:0≤ρ)(hρs:ρ<s^d)
    (hCut:∀z∈closure L.U,‖L.target.ψ z‖≤ρ)
    (hFill:fill L⊆L.source.φ ''closedBall (0:ℂ) r₀):
    ∃M:Frame d G,
      closure M.U⊆L.U∧closure M.V⊆L.V∧fill M=fill L∧
      (∀z, M.source.φ z=L.source.φ ((s:ℂ)*z))∧
      (∀z, M.target.φ z=L.target.φ (((s:ℂ)^d)*z))∧
      (∀z∈closure M.U,‖M.target.ψ z‖≤ρ/s^d)∧
      (deriv M.source.φ 0)=(s:ℂ)*deriv L.source.φ 0∧
      (deriv M.target.φ 0)=(s:ℂ)^d*deriv L.target.φ 0:=by
  have hs0:0<s:=hr₀.trans_lt hrs
  have hsD:0<s^d:=pow_pos hs0 _
  have hsD1:s^d<1:=pow_lt_one₀ hs0.le hs hd.ne'
  let f:ℂ→ℂ:=fun z=>L.source.φ ((s:ℂ)*z)
  let g:ℂ→ℂ:=fun z=>L.target.φ (((s:ℂ)^d)*z)
  have hS:MapsTo (fun z:ℂ=>(s:ℂ)*z) (ball 0 1) (ball 0 1):=by
    intro z hz
    rw[mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs0.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hs0).trans (by simpa using hs)
  have hT:MapsTo (fun z:ℂ=>(s:ℂ)^d*z) (ball 0 1) (ball 0 1):=by
    intro z hz
    rw[mem_ball_zero_iff,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs0.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hsD).trans (by simpa using hsD1)
  have hf:DifferentiableOn ℂ f (ball 0 1):=
    L.source.φd.comp (show DifferentiableOn ℂ (fun z : ℂ => (s:ℂ)*z) (ball 0 1) by fun_prop) hS
  have hg:DifferentiableOn ℂ g (ball 0 1):=
    L.target.φd.comp (show DifferentiableOn ℂ (fun z : ℂ => (s:ℂ)^d*z) (ball 0 1) by fun_prop) hT
  have hSN:(s:ℂ)≠0:=by exact_mod_cast hs0.ne'
  have hfi:InjOn f (ball 0 1):=fun z hz w hw he=>
    mul_left_cancel₀ hSN (L.source.φb.injOn (hS hz) (hS hw) he)
  have hgi:InjOn g (ball 0 1):=fun z hz w hw he=>
    mul_left_cancel₀ (pow_ne_zero _ hSN) (L.target.φb.injOn (hT hz) (hT hw) he)
  have hf0:f 0=0:=by simp[f,L.source.φ0]
  have hg0:g 0=G 0:=by simp[g,L.target.φ0]
  let C₁:=frameDiskCoordinates hf hfi hf0
  let C₂:=frameDiskCoordinates hg hgi hg0
  have hU:f ''ball (0:ℂ) 1=L.source.φ ''ball (0:ℂ) s:=by
    change (fun z : ℂ => L.source.φ ((s:ℂ)*z)) ''ball (0:ℂ) 1=_
    rw[←image_image L.source.φ (fun z : ℂ => (s:ℂ)*z),actual_scaled_subdisk_image hs0]
  have hV:g ''ball (0:ℂ) 1=L.target.φ ''ball (0:ℂ) (s^d):=by
    change (fun z : ℂ => L.target.φ ((s:ℂ)^d*z)) ''ball (0:ℂ) 1=_
    rw[←image_image L.target.φ (fun z : ℂ => (s:ℂ)^d*z),show (s:ℂ)^d=((s^d:ℝ):ℂ) by norm_cast,
      actual_scaled_subdisk_image hsD]
  obtain ⟨hUo,hUc,hUk,hUcl,hUU,_,_,_⟩:=actual_analytic_subdisk L.source ⟨hs0,hs⟩
  obtain ⟨hVo,hVc,hVk,hVcl,hVV,_,_,_⟩:=actual_analytic_subdisk L.target ⟨hsD,hsD1⟩
  have hNest:closure (f ''ball (0:ℂ) 1)⊆g ''ball (0:ℂ) 1:=by
    intro z hz
    have hzL: z∈L.U:=hUU (hU ▸ hz)
    rw[hV]
    exact ⟨L.target.ψ z,mem_ball_zero_iff.2 ((hCut z (subset_closure hzL)).trans_lt hρs),
      L.target.left _ (L.strict (subset_closure hzL))⟩
  have hPower:∀w∈ball (0:ℂ) 1,G (f w)=g (L.ω*w^d):=by
    intro w hw
    rw[show f w=L.source.φ ((s:ℂ)*w) from rfl,L.power _ (hS hw)]
    dsimp[g]
    congr 1
    ring
  let M:Frame d G:=⟨f ''ball 0 1,g ''ball 0 1,hU.symm ▸ hUo,hV.symm ▸ hVo,
    hU.symm ▸ hUk,hNest,C₁,C₂,L.ω,L.phase,hPower⟩
  have hMU:closure M.U⊆L.U:=by change closure (f ''ball 0 1)⊆L.U;rw[hU];exact hUU
  have hMV:closure M.V⊆L.V:=by change closure (g ''ball 0 1)⊆L.V;rw[hV];exact hVV
  have hK:fill L⊆M.U:=by
    change fill L⊆f ''ball 0 1
    rw[hU]
    exact hFill.trans (image_mono (closedBall_subset_ball hrs))
  have hF:fill M=fill L:=by
    apply actual_two_frames_same_survivor M L (W:=M.U)
    · exact fill_sub_source M
    · exact hK
    · exact subset_rfl
    · exact subset_closure.trans hMU
    · exact fun _ _=>rfl
  have hψ:∀z∈closure M.U,L.target.ψ z=(s:ℂ)^d*M.target.ψ z:=by
    intro z hz
    have hzV:z∈M.V:=M.strict hz
    have hMψ:=M.target.ψb.mapsTo hzV
    have he:M.target.φ (M.target.ψ z)=z:=M.target.left _ hzV
    change L.target.φ (((s:ℂ)^d)*M.target.ψ z)=z at he
    calc L.target.ψ z=L.target.ψ (L.target.φ (((s:ℂ)^d)*M.target.ψ z)):=congrArg L.target.ψ he.symm
      _=_:=L.target.right _ (hT hMψ)
  have hCut':∀z∈closure M.U,‖M.target.ψ z‖≤ρ/s^d:=by
    intro z hz
    have hle:=hCut z (subset_closure (hMU hz))
    rw[hψ z hz,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs0.le] at hle
    exact (le_div_iff₀ hsD).2 (by simpa[mul_comm] using hle)
  have hD₁:deriv f 0=(s:ℂ)*deriv L.source.φ 0:=by
    dsimp[f]
    rw[deriv_comp_mul_left,mul_zero,smul_eq_mul]
  have hD₂:deriv g 0=(s:ℂ)^d*deriv L.target.φ 0:=by
    dsimp[g]
    rw[deriv_comp_mul_left,mul_zero,smul_eq_mul]
  exact ⟨M,hMU,hMV,hF,fun _=>rfl,fun _=>rfl,hCut',hD₁,hD₂⟩
end GeneralMultibrot.ActualPrimitiveCompactSubframe
