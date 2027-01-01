/- Uniform actual normalized disk frames from quantitative Euclidean
room of the true recovered polynomial domain. The source/target
maps are normalized by the actual moving scale Z, not by a silent
choice of Taylor coefficient. -/
module
public import GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
public import GeneralMultibrot.ActualPrimitiveUniformDiskCap
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
open GeneralMultibrot.ActualPrimitiveUniformDiskCap
namespace GeneralMultibrot.ActualPrimitiveRecoveryFrameBounds
set_option maxHeartbeats 2700000

/-- Schwarz on the physical inner disk and the actual forward
Riemann disk gives lower and upper conformal radii. -/
theorem actual_recovery_disk_derivative_bounds {U:Set ℂ}{q:ℂ}(hU:IsOpen U)
    (A:RecoveryDisk U q){b B:ℝ}(hb:0<b)(hRoom:ball q b⊆U)
    (hq:q∈U)(hBound:∀z∈U,dist z q≤B):
    b≤‖deriv A.φ 0‖∧‖deriv A.φ 0‖≤B:=by
  have hMap:MapsTo A.φ (ball (0:ℂ) 1) (closedBall (A.φ 0) B):=by
    intro z hz
    rw[A.φ0,mem_closedBall]
    exact hBound _ (A.φb.mapsTo hz)
  have hHi:=Complex.norm_deriv_le_div_of_mapsTo_ball A.φd hMap one_pos
  rw[div_one] at hHi
  have hψM:MapsTo A.ψ (ball q b) (closedBall (A.ψ q) 1):=by
    intro z hz
    rw[A.ψ0]
    exact ball_subset_closedBall (A.ψb.mapsTo (hRoom hz))
  have hψ:=Complex.norm_deriv_le_div_of_mapsTo_ball (A.ψd.mono hRoom) hψM hb
  have hφD:HasDerivAt A.φ (deriv A.φ 0) 0:=
    (A.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hψD:HasDerivAt A.ψ (deriv A.ψ q) q:=(A.ψd.differentiableAt (hU.mem_nhds hq)).hasDerivAt
  have hComp:HasDerivAt (A.ψ∘A.φ) (deriv A.ψ q*deriv A.φ 0) 0:=by
    have hD:HasDerivAt A.ψ (deriv A.ψ q) (A.φ 0):=by rw[A.φ0];exact hψD
    exact hD.comp 0 hφD
  have he:(A.ψ∘A.φ)=ᶠ[𝓝 (0:ℂ)] id:=
    (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono A.right
  have hProd:deriv A.ψ q*deriv A.φ 0=1:=by
    rw[←hComp.deriv,he.deriv_eq]
    simp
  have hN:=congrArg norm hProd
  rw[norm_mul,norm_one] at hN
  have hφPos:0<‖deriv A.φ 0‖:=
    norm_pos_iff.2 (fun hh=>by rw[hh,mul_zero] at hProd;exact zero_ne_one hProd)
  have h1:1≤(1/b)*‖deriv A.φ 0‖:=
    by simpa only [hN] using mul_le_mul_of_nonneg_right hψ hφPos.le
  refine ⟨?_,hHi⟩
  by_contra! hh
  have hh':(1/b)*‖deriv A.φ 0‖<(1/b)*b:=mul_lt_mul_of_pos_left hh (one_div_pos.2 hb)
  rw[one_div_mul_cancel hb.ne'] at hh'
  linarith

/-- Actual physical recovery frames normalized by Z. Uniform bounds
are derived from same-scale geometric quantities; the compact caps
are genuine Riemann images. -/
theorem actual_uniform_recovery_frame_bounds {δ C D₀:ℝ}
    (hδ:0<δ)(hC:0<C)(hD₀:0<D₀):
    ∃b B ρ r:ℝ,0<b∧0<B∧0<ρ∧ρ<1∧0<r∧r<1∧
    ∀{d p:ℕ}{c Z:ℂ},Z≠0→∀{K:Set ℂ},
      IsCompact K→IsPreconnected K→(0:ℂ)∈K→Z∈K→Metric.diam K=‖Z‖*D₀→
      ∀{U V:Set ℂ},IsOpen U→IsOpen V→IsPreconnected (closure U)→K⊆U→closure U⊆V→
      (∀x∈K,ball x (δ*Metric.diam K)⊆U)→
      (∀x∈closure U,ball x (δ*Metric.diam K)⊆V)→
      (∀x∈U,‖x‖≤C*Metric.diam K)→
      (∀x∈V,dist x Z≤C*Metric.diam K)→
      ∀A:RecoveryDisk U 0,∀E:RecoveryDisk V Z,∀ω:ℂ,‖ω‖=1→
      (∀w∈ball (0:ℂ) 1,((criticalIter d c)^[p]) (A.φ w)=E.φ (ω*w^d))→
      let f:ℂ→ℂ:=fun z=>A.φ z/Z
      let g:ℂ→ℂ:=fun z=>E.φ z/Z
      let H:ℂ→ℂ:=fun z=>((criticalIter d c)^[p]) (Z*z)/Z
      let L:=ball (0:ℂ) 1
      DifferentiableOn ℂ f L∧InjOn f L∧f 0=0∧b≤‖deriv f 0‖∧‖deriv f 0‖≤B∧
      DifferentiableOn ℂ g L∧InjOn g L∧g 0=1∧b≤‖deriv g 0‖∧‖deriv g 0‖≤B∧
      f '' L⊆g ''closedBall (0:ℂ) ρ∧
      (∀x∈K,x/Z∈f ''closedBall (0:ℂ) r)∧
      ∀w∈L,H (f w)=g (ω*w^d):=by
  obtain ⟨r,hr,hr1,hCap⟩:=actual_uniform_disk_cap hδ hC
  let C':ℝ:=2*C
  have hC':0<C':=by dsimp[C'];positivity
  obtain ⟨ρ,hρ,hρ1,hCap'⟩:=actual_uniform_disk_cap hδ hC'
  let b:=δ*D₀
  let B:=C*D₀
  refine ⟨b,B,ρ,r,by dsimp[b];positivity,by dsimp[B];positivity,hρ,hρ1,hr,hr1,?_⟩
  intro d p c Z hZ K hK hConn h0 h1 hScale U V hU hV hUconn hKU hUV hRoom hRoom' hUrad hVrad A E ω hω hPower
  let D:=Metric.diam K
  have hD:0<D:=by rw[show D=‖Z‖*D₀ from hScale];positivity
  have h0U: (0:ℂ)∈U:=hKU h0
  have hZU:Z∈U:=hKU h1
  have hZV:Z∈V:=hUV (subset_closure hZU)
  have hZCl:Z∈closure U:=subset_closure hZU
  have hUL:U⊆V:=subset_closure.trans hUV
  have hU':∀x∈U,dist x 0≤C*D:=by simpa only [dist_zero_right] using hUrad
  have hUCl:∀z∈closure U,‖z‖≤C*D:=by
    have hSub:U⊆{z:ℂ|‖z‖≤C*D}:=fun z hz=>hUrad z hz
    exact fun z hz=>closure_minimal hSub (isClosed_le continuous_norm continuous_const) hz
  have hBound':∀z∈closure U,dist z Z≤C'*D:=by
    intro z hz
    have hZrad:=hUrad Z hZU
    have hh:=dist_triangle z 0 Z
    rw[dist_zero_right,dist_zero_left] at hh
    dsimp[C']
    nlinarith[hUCl z hz,hZrad]
  have hAφ:=actual_recovery_disk_derivative_bounds hU A (mul_pos hδ hD)
    (hRoom 0 h0) h0U hU'
  have hEφ:=actual_recovery_disk_derivative_bounds hV E (mul_pos hδ hD)
    (hRoom' Z hZCl) hZV hVrad
  have hKA:∀z∈K,‖A.ψ z‖≤r:=hCap hD hConn h0 hKU A.ψ0 A.ψd A.ψb.mapsTo
    hRoom (fun z hz=>hU' z (hKU hz))
  have hUE:∀z∈closure U,‖E.ψ z‖≤ρ:=hCap' hD hUconn hZCl hUV E.ψ0 E.ψd E.ψb.mapsTo hRoom' hBound'
  let f:ℂ→ℂ:=fun z=>A.φ z/Z
  let g:ℂ→ℂ:=fun z=>E.φ z/Z
  let H:ℂ→ℂ:=fun z=>((criticalIter d c)^[p]) (Z*z)/Z
  let L:=ball (0:ℂ) 1
  have hFDer:deriv f 0=deriv A.φ 0/Z:=((A.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.div_const Z).deriv
  have hGDer:deriv g 0=deriv E.φ 0/Z:=((E.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.div_const Z).deriv
  have hZd:0<‖Z‖:=norm_pos_iff.2 hZ
  have hBound:∀x:ℝ,δ*D≤x→x≤C*D→b≤x/‖Z‖∧x/‖Z‖≤B:=by
    intro x hL hR
    rw[show D=‖Z‖*D₀ from hScale] at hL hR
    constructor
    · exact (le_div_iff₀ hZd).2 (by dsimp[b];nlinarith[hL])
    · exact (div_le_iff₀ hZd).2 (by dsimp[B];nlinarith[hR])
  have hF:=hBound _ hAφ.1 hAφ.2
  have hG:=hBound _ hEφ.1 hEφ.2
  -- Explicit derivative identities without unfolding the normalized maps.
  have hfBounds:b≤‖deriv f 0‖∧‖deriv f 0‖≤B:=by rw[hFDer,norm_div];exact hF
  have hgBounds:b≤‖deriv g 0‖∧‖deriv g 0‖≤B:=by rw[hGDer,norm_div];exact hG
  change DifferentiableOn ℂ f L∧InjOn f L∧f 0=0∧b≤‖deriv f 0‖∧‖deriv f 0‖≤B∧
      DifferentiableOn ℂ g L∧InjOn g L∧g 0=1∧b≤‖deriv g 0‖∧‖deriv g 0‖≤B∧
      f '' L⊆g ''closedBall (0:ℂ) ρ∧
      (∀x∈K,x/Z∈f ''closedBall (0:ℂ) r)∧∀w∈L,H (f w)=g (ω*w^d)
  refine ⟨A.φd.div_const _,?_,by simp[f,A.φ0],hfBounds.1,hfBounds.2,
    E.φd.div_const _,?_,by simp[g,E.φ0,hZ],hgBounds.1,hgBounds.2,?_,?_,?_⟩
  · intro x hx y hy he
    exact A.φb.injOn hx hy ((div_left_inj' hZ).1 he)
  · intro x hx y hy he
    exact E.φb.injOn hx hy ((div_left_inj' hZ).1 he)
  · rintro _ ⟨w,hw,rfl⟩
    have hu:=A.φb.mapsTo hw
    refine ⟨E.ψ (A.φ w),mem_closedBall_zero_iff.2 (hUE _ (subset_closure hu)),?_⟩
    simp[g,f,E.left _ (hUL hu)]
  · intro x hx
    refine ⟨A.ψ x,mem_closedBall_zero_iff.2 (hKA x hx),?_⟩
    simp[f,A.left _ (hKU hx)]
  · intro w hw
    change (criticalIter d c)^[p] (Z*(A.φ w/Z))/Z=E.φ (ω*w^d)/Z
    rw[show Z*(A.φ w/Z)=A.φ w by field_simp,hPower w hw]

end GeneralMultibrot.ActualPrimitiveRecoveryFrameBounds
