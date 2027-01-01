/- Actual compactly nested proper centered frames persist on the
whole evaluation-zero Banach hyperplane. Use the already proved
near-power normal factor and a genuine inverse disk; no straightening
or connectedness premise for the perturbation is inserted. -/
module
public import GeneralMultibrot.ActualPrimitiveCenterBanachOrderRoom
public import Mathlib.Analysis.Analytic.Order
public import GeneralMultibrot.ActualPrimitiveFramedLimits
public import GeneralMultibrot.ActualPrimitiveFramedCenterClassZero

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveCenterEvaluationResidual
open GeneralMultibrot.ActualPrimitiveCenterBanachOrderRoom
open GeneralMultibrot.FramedUnicriticalGerm GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveFramedLimits
open GeneralMultibrot.ActualGRHolomorphicDiskMotion
open GeneralMultibrot.ActualPrimitiveFramedCenterClassZero
open TauCeti NoWanderingDomains
namespace GeneralMultibrot.ActualPrimitiveRecenteredBanachProperFrame
set_option autoImplicit false
set_option maxHeartbeats 6500000

def recenteredNormal {d:ℕ}{X:Set ℂ}{q₀:Tan d X}(L:Frame d (fn q₀))
    (q:Tan d X)(z:ℂ):ℂ:=centerNormal L q z-centerNormal L q 0

theorem actual_tan_centered_order {d:ℕ}(hd:0<d){X:Set ℂ}(hX:IsOpen X)
    (h0:(0:ℂ)∈X)(q:Tan d X):
    analyticOrderAt (fun z=>fn q z-fn q 0) 0=(d:ℕ∞):=by
  have hN:=fn_nrm hd hX h0 q
  have hB:(fun z=>fn q z-fn q 0-z^d)=O[𝓝 (0:ℂ)] fun z:ℂ=>z^(d+1):=hN
  have hL:=hB.trans_isLittleO (Asymptotics.isLittleO_pow_pow (Nat.lt_succ_self d))
  have hTheta:(fun z=>fn q z-fn q 0)=Θ[𝓝 (0:ℂ)] fun z:ℂ=>z^d:=by
    have hh:=hL.right_isTheta_add.symm
    change (fun z => fn q z - fn q 0 - z ^ d + z ^ d) =Θ[𝓝 (0:ℂ)] fun z:ℂ => z^d at hh
    simpa only[sub_add_cancel] using hh
  have hAn:AnalyticAt ℂ (fun z=>fn q z-fn q 0) 0:=
    ((fn_diff q).1.analyticAt (hX.mem_nhds h0)).sub analyticAt_const
  rw[hAn.analyticOrderAt_eq_of_isTheta (analyticAt_id.pow d) hTheta]
  change analyticOrderAt ((id:ℂ→ℂ)^d) 0=(d:ℕ∞)
  simp[analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]

theorem actual_recentered_normal_order {d:ℕ}(hd:0<d){X:Set ℂ}(hX:IsOpen X)
    (h0:(0:ℂ)∈X){q₀ q:Tan d X}
    (L:Frame d (fn q₀))(hVal:fn q 0∈L.V):
    analyticOrderAt (recenteredNormal L q) 0=(d:ℕ∞):=by
  have hPhi:AnalyticAt ℂ L.source.φ 0:=L.source.φd.analyticAt (ball_mem_nhds _ one_pos)
  have hPhiD:deriv L.source.φ 0≠0:=
    ProperExterior.deriv_ne_zero_of_injOn isOpen_ball L.source.φd L.source.φb.injOn (mem_ball_self one_pos)
  let P:ℂ→ℂ:=fun w=>L.target.ψ w-L.target.ψ (fn q 0)
  have hP:AnalyticAt ℂ P (fn q 0):=
    (L.target.ψd.analyticAt (L.Vopen.mem_nhds hVal)).sub analyticAt_const
  have hD:deriv P (fn q 0)≠0:=by
    have hψ:=ProperExterior.deriv_ne_zero_of_injOn L.Vopen L.target.ψd L.target.ψb.injOn hVal
    simpa[P] using hψ
  have hOne:=hP.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp[P]) hD
  have hF:AnalyticAt ℂ (fn q) 0:=(fn_diff q).1.analyticAt (hX.mem_nhds h0)
  have he:recenteredNormal L q=(P∘fn q)∘ L.source.φ:=by
    funext z
    simp[recenteredNormal,centerNormal,P,L.source.φ0]
  rw[he,analyticOrderAt_comp_of_deriv_ne_zero hPhi hPhiD,L.source.φ0,
    hP.analyticOrderAt_comp hF,hOne,actual_tan_centered_order hd hX h0 q,one_mul]

theorem actual_recentered_nearby_proper_frame {d:ℕ}(hd:2≤d){X:Set ℂ}(hX:IsOpen X)
    (h0:(0:ℂ)∈X){q₀:Tan d X}
    (L:Frame d (fn q₀))(hUX:closure L.U⊆X)
    {r₀:ℝ}(hr₀:0<r₀)(hr₀1:r₀<1):
    ∀ᶠ q in 𝓝 q₀,∃K:Frame d (fn q),K.U⊆L.U∧K.V⊆L.V∧
      L.source.φ ''closedBall (0:ℂ) r₀⊆K.U:=by
  have h0U:(0:ℂ)∈L.U:=by rw[←L.source.φ0];exact L.source.φb.mapsTo (mem_ball_self one_pos)
  obtain ⟨v,hv,hmax⟩:=L.compact.exists_isMaxOn ⟨0,subset_closure h0U⟩
    (L.target.ψd.continuousOn.norm.mono L.strict)
  let ρ₀:=‖L.target.ψ v‖
  have hρ0:0≤ρ₀:=norm_nonneg _
  have hρ1:ρ₀<1:=mem_ball_zero_iff.1 (L.target.ψb.mapsTo (L.strict hv))
  have hBound:∀z∈closure L.U,‖L.target.ψ z‖≤ρ₀:=fun z hz=>hmax hz
  have hNear:∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),ρ₀<s^d:=
    ((continuous_id.pow d).continuousAt.eventually
      (Ioi_mem_nhds (show ρ₀<(1:ℝ)^d by simpa using hρ1))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs0,hρs⟩:=((eventually_mem_set.mpr (Ioo_mem_nhdsLT hr₀1)).and hNear).exists
  have hs:s∈Ioo (0:ℝ) 1:=⟨hr₀.trans hs0.1,hs0.2⟩
  let S:ℝ:=(s+1)/2
  let R:ℝ:=(S+1)/2
  let r:ℝ:=(R+1)/2
  have hsS:s<S:=by dsimp[S];linarith[hs.2]
  have hSR:S<R:=by dsimp[R,S];linarith[hs.2]
  have hRr:R<r:=by dsimp[r,R,S];linarith[hs.2]
  have hr1:r<1:=by dsimp[r,R,S];linarith[hs.2]
  have hS:0<S:=hs.1.trans hsS
  let τ:ℝ:=min ((S-s)/2) (min (s/2) (min (1/4) ((s-r₀)/2)))
  have hτ:0<τ:=lt_min (half_pos (sub_pos.2 hsS)) (lt_min (half_pos hs.1) (lt_min (by norm_num) (half_pos (sub_pos.2 hs0.1))))
  have hτS:τ≤(S-s)/2:=min_le_left _ _
  have hτs:τ≤s/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hτ4:τ≤1/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτr:τ≤(s-r₀)/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε,hε,hRoot⟩:=actual_near_power_normal_form (by omega : 0<d) L.phase hS hSR hRr τ hτ
  let η:ℝ:=min (ε/3) (min ((s^d-ρ₀)/2) ((1-s^d)/2))
  have hη:0<η:=lt_min (by positivity) (lt_min (half_pos (sub_pos.2 hρs))
    (half_pos (sub_pos.2 (pow_lt_one₀ hs.1.le hs.2 (by omega:d≠0)))))
  have hηε:η≤ε/3:=min_le_left _ _
  have hηρ:η≤(s^d-ρ₀)/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hη1:η≤(1-s^d)/2:=(min_le_right _ _).trans (min_le_right _ _)
  have hRoom:=actual_center_normal_room (by omega : 0<d) hX L hUX (hS.trans (hSR.trans hRr)) hr1 hη
  filter_upwards[hRoom] with q hqRoom
  obtain ⟨hMap,hHol,hClose⟩:=hqRoom
  let α:ℂ:=centerNormal L q 0
  have hα:‖α‖<η:=by
    simpa[α,zero_pow (by omega:d≠0)] using hClose 0 (mem_closedBall_self (hS.trans (hSR.trans hRr)).le)
  have hVal:fn q 0∈L.V:=by simpa[L.source.φ0] using hMap 0 (mem_closedBall_self (hS.trans (hSR.trans hRr)).le)
  have hOrd:=actual_recentered_normal_order (by omega : 0<d) hX h0 L hVal
  have hHol':DifferentiableOn ℂ (recenteredNormal L q) (ball 0 r):=hHol.sub (differentiableOn_const (centerNormal L q 0))
  obtain ⟨u,hu,hu0,huPow,huClose⟩:=hRoot (recenteredNormal L q) hHol' hOrd
    (fun z hz=>by
      have hc:=hClose z (closedBall_subset_closedBall hRr.le (sphere_subset_closedBall hz))
      dsimp[recenteredNormal]
      rw[show centerNormal L q z-centerNormal L q 0-z^d*L.ω=
        (centerNormal L q z-z^d*L.ω)-α by dsimp[α];ring]
      exact (norm_sub_le _ _).trans (by linarith))
  obtain ⟨T,hTd,hTMap,hRight,hTClose⟩:=actual_near_identity_inverse hs.1
    (by linarith[hτS,hsS] : s+τ<S) hSR hτ.le (by linarith[hs.1,hτs]) hτ.le hτ4 hu
    (fun z hz=>(huClose z hz).1) (fun z hz=>(huClose z hz).2)
  have hT0:T 0=0:=by
    have hD(z:ℂ)(hz:z∈closedBall (0:ℂ) S):DifferentiableAt ℂ (fun w=>u w-w) z:=
      (hu.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hSR hz))).sub differentiableAt_id
    have hB(z:ℂ)(hz:z∈closedBall (0:ℂ) S):‖deriv (fun w=>u w-w) z‖≤τ:=by
      change ‖deriv (u-id) z‖≤τ
      rw[((hu.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hSR hz))).hasDerivAt.sub (hasDerivAt_id z)).deriv]
      exact (huClose z hz).2
    have hL:= (convex_closedBall (0:ℂ) S).norm_image_sub_le_of_norm_deriv_le hD hB
      (mem_closedBall_self hS.le) (ball_subset_closedBall (hTMap (mem_ball_self hs.1)))
    simp only[hu0,hRight 0 (mem_ball_self hs.1),sub_zero,zero_sub,norm_neg] at hL
    exact norm_eq_zero.1 (by nlinarith[norm_nonneg (T 0)])
  let k:ℂ:=(s:ℂ)^d
  have hk0:k≠0:=pow_ne_zero _ (by exact_mod_cast hs.1.ne')
  have hkN:‖k‖=s^d:=by simp[k,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
  let φ:ℂ→ℂ:=fun z=>L.source.φ (T ((s:ℂ)*z))
  let ψ:ℂ→ℂ:=fun z=>L.target.φ (α+k*z)
  have hScale:MapsTo (fun z:ℂ=>(s:ℂ)*z) (ball 0 1) (ball 0 s):=by
    intro z hz
    rw[mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
    exact mul_lt_of_lt_one_right hs.1 (mem_ball_zero_iff.1 hz)
  have hTs:MapsTo T (ball 0 s) (ball 0 1):=fun z hz=>ball_subset_ball (by dsimp[S];linarith[hs.2]) (hTMap hz)
  have hφd:DifferentiableOn ℂ φ (ball 0 1):=
    L.source.φd.comp (hTd.comp ((differentiableOn_const _).mul differentiableOn_id) hScale)
      (hTs.comp hScale)
  have hφi:InjOn φ (ball 0 1):=by
    intro z hz w hw he
    have hT:=L.source.φb.injOn (hTs (hScale hz)) (hTs (hScale hw)) he
    have h:=congrArg u hT
    rw[hRight _ (hScale hz),hRight _ (hScale hw)] at h
    exact mul_left_cancel₀ (by exact_mod_cast hs.1.ne') h
  have hφ0:φ 0=0:=by simp[φ,hT0,L.source.φ0]
  have hKscale:MapsTo (fun z:ℂ=>α+k*z) (ball 0 1) (ball 0 1):=by
    intro z hz
    rw[mem_ball_zero_iff]
    have he:‖k*z‖<s^d:=by rw[norm_mul,hkN];exact mul_lt_of_lt_one_right (pow_pos hs.1 _) (mem_ball_zero_iff.1 hz)
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hψd:DifferentiableOn ℂ ψ (ball 0 1):=
    L.target.φd.comp ((differentiableOn_const α).add ((differentiableOn_const _).mul differentiableOn_id)) hKscale
  have hψi:InjOn ψ (ball 0 1):=by
    intro z hz w hw he
    exact mul_left_cancel₀ hk0 (add_left_cancel (L.target.φb.injOn (hKscale hz) (hKscale hw) he))
  have hψ0:ψ 0=fn q 0:=by
    change L.target.φ (α+k*0)=fn q 0
    rw[mul_zero,add_zero]
    change L.target.φ (L.target.ψ (fn q (L.source.φ 0)))=fn q 0
    rw[L.source.φ0,L.target.left _ hVal]
  let U:=φ ''ball (0:ℂ) 1
  let V:=ψ ''ball (0:ℂ) 1
  have hU:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hφd hφi
  have hV:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hψd hψi
  have hUL:U⊆L.U:=by rintro _ ⟨z,hz,rfl⟩;exact L.source.φb.mapsTo (hTs (hScale hz))
  have hVL:V⊆L.V:=by rintro _ ⟨z,hz,rfl⟩;exact L.target.φb.mapsTo (hKscale hz)
  have hComp:IsCompact (closure U):=L.compact.of_isClosed_subset isClosed_closure (closure_mono hUL)
  have hStrict:closure U⊆V:=by
    intro z hz
    have hzL:=closure_mono hUL hz
    have hzV:=L.strict hzL
    have hW:(L.target.ψ z-α)/k∈ball (0:ℂ) 1:=by
      rw[mem_ball_zero_iff,norm_div,hkN,div_lt_one (pow_pos hs.1 _)]
      exact (norm_sub_le _ _).trans_lt (by linarith[hBound z hzL])
    refine ⟨(L.target.ψ z-α)/k,hW,?_⟩
    change L.target.φ (α+k*((L.target.ψ z-α)/k))=z
    rw[show α+k*((L.target.ψ z-α)/k)=L.target.ψ z by field_simp;ring,L.target.left z hzV]
  let D₁:=frameDiskCoordinates hφd hφi hφ0
  let D₂:=frameDiskCoordinates hψd hψi hψ0
  have hPow:∀w∈ball (0:ℂ) 1,fn q (D₁.φ w)=D₂.φ (L.ω*w^d):=by
    intro w hw
    let z:=T ((s:ℂ)*w)
    have hzS:z∈ball 0 S:=hTMap (hScale hw)
    have hzR:z∈ball 0 R:=ball_subset_ball hSR.le hzS
    have hqV:fn q (L.source.φ z)∈L.V:=hMap z (ball_subset_closedBall (ball_subset_ball hRr.le hzR))
    have hqEq:=huPow z hzR
    change L.target.ψ (fn q (L.source.φ z))-α=L.ω*(u z)^d at hqEq
    rw[show u z=(s:ℂ)*w from hRight _ (hScale hw),mul_pow] at hqEq
    change fn q (L.source.φ z)=L.target.φ (α+k*(L.ω*w^d))
    rw[show k*(L.ω*w^d)=L.ω*((s:ℂ)^d*w^d) by dsimp[k];ring,←hqEq]
    rw[show α+(L.target.ψ (fn q (L.source.φ z))-α)=L.target.ψ (fn q (L.source.φ z)) by ring,
      L.target.left _ hqV]
  let K:Frame d (fn q):=⟨U,V,hU,hV,hComp,hStrict,D₁,D₂,L.ω,L.phase,hPow⟩
  have hInside:L.source.φ ''closedBall (0:ℂ) r₀⊆K.U:=by
    rintro _ ⟨z,hz,rfl⟩
    have hzS:z∈ball (0:ℂ) S:=closedBall_subset_ball (hs0.1.trans hsS) hz
    have huz:‖u z‖<s:=by
      have hC:‖u z-z‖≤τ:=(huClose z (ball_subset_closedBall hzS)).1
      have hZ:‖z‖≤r₀:=mem_closedBall_zero_iff.1 hz
      exact (show ‖u z‖≤‖u z-z‖+‖z‖ by
        simpa only[sub_add_cancel] using norm_add_le (u z-z) z).trans_lt (by linarith)
    have hUz:u z∈ball (0:ℂ) s:=mem_ball_zero_iff.2 huz
    have hTs':T (u z)∈ball (0:ℂ) S:=hTMap hUz
    have huEq:u (T (u z))=u z:=hRight _ hUz
    have hD(w:ℂ)(hw:w∈closedBall (0:ℂ) S):DifferentiableAt ℂ (fun w=>u w-w) w:=
      (hu.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hSR hw))).sub differentiableAt_id
    have hB(w:ℂ)(hw:w∈closedBall (0:ℂ) S):‖deriv (fun w=>u w-w) w‖≤τ:=by
      change ‖deriv (u-id) w‖≤τ
      rw[((hu.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hSR hw))).hasDerivAt.sub (hasDerivAt_id w)).deriv]
      exact (huClose w hw).2
    have hL:‖(u (T (u z))-T (u z))-(u z-z)‖≤τ*‖T (u z)-z‖:=
      (convex_closedBall (0:ℂ) S).norm_image_sub_le_of_norm_deriv_le hD hB
        (ball_subset_closedBall hzS) (ball_subset_closedBall hTs')
    rw[huEq,show (u z-T (u z))-(u z-z)=-(T (u z)-z) by ring,norm_neg] at hL
    have hzEq:T (u z)=z:=sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith[norm_nonneg (T (u z)-z)]))
    have hs0':(s:ℂ)≠0:=by exact_mod_cast hs.1.ne'
    have hw:u z/(s:ℂ)∈ball (0:ℂ) 1:=by
      rw[mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.1.le,div_lt_one hs.1]
      exact huz
    refine ⟨u z/(s:ℂ),hw,?_⟩
    change L.source.φ (T ((s:ℂ)*(u z/(s:ℂ))))=L.source.φ z
    rw[show (s:ℂ)*(u z/(s:ℂ))=u z by field_simp,hzEq]
  exact ⟨K,hUL,hVL,hInside⟩


end GeneralMultibrot.ActualPrimitiveRecenteredBanachProperFrame
