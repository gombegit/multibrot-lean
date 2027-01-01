/- Source-only. Identify the actual alternative retained pin G,
at EVERY absolute phase, with the native outer strip and
bounded integer correction relative to the original retained
X.cross.G. The true B10 pin square and original returned/raw
ray produce the same based landing; exact normalized hSheet
and genuine physical ring calibration produce the native germ.
There is no arbitrary replacement of the underlying path. -/
module
public import GeneralMultibrot.ActualB13NativeShiftPrescribedLabel
public import GeneralMultibrot.ActualB13ActualTuplePinSquaresSheetForward
public import GeneralMultibrot.ActualB8OwnRingCalibration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 10000000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_retained_cross_pin_native_germ_bound_for_label
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    {n:ℕ}{ϑ Emax:ℝ}(R:RetainedActualB10PinTuple X n ϑ Emax)
    (i:Fin (T.p n))(j:Fin (T.q n))
    {J J' G G₀:ℂ→ℂ}
    (hJm:MapsTo J 𝔻 𝔻)(hJ'd:DifferentiableOn ℂ J' 𝔻)(hJ'0:J' 0=0)
    (hGd:DifferentiableOn ℂ G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    {Calt:ℝ}(hGNear:dd 0 (G 0)≤Calt)
    (hLowG₀:Tendsto (fun t=>G₀ (R.returned (R.β,t))) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hPhys:∀z∈𝔻,(V.W (n+1) (T.child n i j)).Φ (G z)=(V.W n i).Φ z)
    (hSquare:EqOn (G∘J∘R.D) (J'∘G₀) 𝔻)
    (hForward:∀z∈𝔻,(V.W n i).Φ (J z)=(criticalIter d c)^[i.val]
      ((V.W n (b13PinZero T n)).Φ (((V.full n (b13PinZero T n)).data.Dyn.G^[T.q n-j.val]) z)))
    (hSheet:∀z∈S ((V.W n i).childH j),
      (V.W (n+1) (T.child n i j)).p (G (((V.W n i).g j).T' z))=
      (V.W (n+1) (T.child n i j)).R.P ((X.cross.τ n i j).T z))
    (u':Fin (T.q (n+1)))
    (hTarget:phaseAngle ((d:ℝ)^((T.child n i j).val)*R.α)=
      phaseAngle ((V.full (n+1) (T.child n i j)).data.outer.Θ u'))
    {δ:ℝ}(hδ:0<δ)(hC:0≤C)(hCx:0≤Cx)(hCa:0≤Calt)
    (hδBig:∀k:Fin (T.q (n+1)),δ≤Metric.diam
      ((V.W (n+1) (T.child n i j)).D.ψ '' ((V.W (n+1) (T.child n i j)).A.H ''
        T.K (n+2) (T.child (n+1) (T.child n i j) k)))):
    ∃k:ℤ,
      |(k:ℝ)|≤max 0 (2*(Real.log 2+1-Real.log (δ/4))*Real.exp (C+max Calt Cx))/π∧
      ∀z∈S ((V.W n i).childH j),
      G (((V.W n i).g j).T' z)=X.cross.G n i j u' (((V.W n i).g j).T' (z+k)):=by
  let A:=V.W n i
  let i₀:=b13PinZero T n
  let A₀:=V.W n i₀
  let v:=T.child n i j
  let N:=V.W (n+1) v
  let M:=(V.full (n+1) v).data.outer
  let Ξ:=X.link n i j
  let L:=A.g j
  let zret:=fun t:ℝ=>R.returned (R.β,t)
  let zraw:=fun t:ℝ=>R.raw (R.β,t)
  let u:=fun t:ℝ=>J (R.D (zret t))
  let γ:=L.T∘u
  let f:=G ∘ L.T'
  let y:=(criticalIter d c)^[v.val] (T.cell (n+2)).y
  let r:=T.q n-j.val
  let θ₀:=if r=0 then R.β else (d:ℝ)^(T.p n*(T.q n-r))*R.α
  let σ₀:=fun t:ℝ=>if r=0 then t else (d:ℝ)^(T.p n*(T.q n-r))*(t/(d:ℝ)^(T.p n*T.q n))
  let θ:ℝ:=(d:ℝ)^i.val*θ₀
  let σ:=fun t:ℝ=>(d:ℝ)^i.val*σ₀ t
  have hr:r≤T.q n:=Nat.sub_le _ _
  have hrpos:0<r:=Nat.sub_pos_of_lt j.isLt
  have hidx:b13PinIndex T n r=j:=b13_pin_reverse_exact T n j
  have ht:∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1:=Ioo_mem_nhdsGT one_pos
  have hret:∀ᶠ t:ℝ in 𝓝[>]0,zret t∈𝔻:=ht.mono fun t ht=>R.returnedMap ⟨R.betaI,ht⟩
  have hRaw:∀ᶠ t:ℝ in 𝓝[>]0,R.D (zret t)=zraw t:=ht.mono fun t ht=>R.Dfirst t ht
  have hu:∀ᶠ t:ℝ in 𝓝[>]0,u t∈𝔻:=hret.mono fun t ht=>hJm (R.Dmaps ht)
  have hγ:∀ᶠ t:ℝ in 𝓝[>]0,γ t∈S (A.childH j):=hu.mono fun t ht=>L.maps ht
  have hγ' :∀ᶠ t:ℝ in 𝓝[>]0,L.T' (γ t)=u t:=hu.mono fun t ht=>L.left _ ht
  have hA0:(0:ℂ)∈𝔻:=mem_ball_self one_pos
  have hJ'Low:Tendsto (fun t=>J' (G₀ (zret t))) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have H:=((hJ'd.differentiableAt (isOpen_ball.mem_nhds hA0)).continuousAt.tendsto).comp hLowG₀
    rwa[hJ'0] at H
  have hf0:Tendsto (fun t=>f (γ t)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    refine hJ'Low.congr' ?_
    filter_upwards[hret,hγ'] with t ht hg
    change J' (G₀ (zret t))=G (L.T' (γ t))
    rw[hg]
    exact (hSquare ht).symm
  have hθ₀:θ₀∈landingAngles d hd c ((criticalIter d c)^[j.val*T.p n] (T.cell (n+2)).y):=by
    have h:=R.angle r hr
    rw[hidx] at h
    simpa only[θ₀, show (T.child n (b13PinZero T n) j).val=j.val*T.p n from Nat.add_zero _] using h
  have hθ:θ∈landingAngles d hd c y:=by
    have h:=phase_lands_iterate hd hc.1 hθ₀ i.val
    change θ∈landingAngles d hd c ((criticalIter d c)^[i.val]
      ((criticalIter d c)^[j.val*T.p n] (T.cell (n+2)).y)) at h
    rw[←iterate_add_apply,add_comm] at h
    exact h
  have hσ₀:Tendsto σ₀ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=R.sigma r hr
  have hPow:0<(d:ℝ)^i.val:=by positivity
  have hScale:Tendsto (fun t:ℝ=>(d:ℝ)^i.val*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hu' : Continuous (fun t:ℝ => (d:ℝ)^i.val*t) := by fun_prop
      simpa only [mul_zero] using (hu'.continuousAt.tendsto (x:=(0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards[self_mem_nhdsWithin] with t ht using mul_pos hPow ht
  have hσ:Tendsto σ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=hScale.comp hσ₀
  have hRay₀:∀ᶠ t:ℝ in 𝓝[>]0,
      A₀.Φ (((V.full n i₀).data.Dyn.G^[r]) (zraw t))=physicalStrip hd c (σ₀ t,θ₀):=by
    filter_upwards[ht] with t ht
    rw[←R.lift r hr hrpos.ne' t ht]
    exact R.ray r hr t ht
  have hRay:∀ᶠ t:ℝ in 𝓝[>]0,
      M.B.Q (M.D.φ (M.p (f (γ t))))=physicalStrip hd c (σ t,θ):=by
    filter_upwards[hret,hRaw,hu,hγ',hRay₀,hσ₀.eventually self_mem_nhdsWithin] with t ht hraw hut hg hRay0 hPos
    change N.Φ (G (L.T' (γ t)))=_
    rw[hg,hPhys _ hut]
    change A.Φ (J (R.D (zret t)))=_
    rw[hForward _ (R.Dmaps ht),hraw,hRay0]
    exact physicalStrip_iterate hd hc.1 hPos i.val
  have hy:y∈T.K (n+1) v:=(actual_state_next_flowers hd (T.qBound (n+1)).1 hc (T.yPeriod (n+1))
    (show (0:ℝ)<1 by norm_num) (T.L (n+1)) (T.L (n+2)) (T.G (n+1)) (T.G (n+2))
    (T.cell (n+1)) (T.cell (n+2)) (T.nest (n+1)) v).2.2.1
  have hCal:∀z∈S (A.childH j),M.ring.P (Ξ.ξ z)=N.R.P ((X.cross.τ n i j).T z):=
    actual_calibrated_child_own_ring N.A N.D N.R M.ring N.hR N.hProj
      ((A.childEnd j).af.h_pos) (X.cross.τ n i j) Ξ.diff Ξ.maps Ξ.low Ξ.physical
  have hNativeSheet:∀z∈S (A.childH j),M.p (f z)=M.ring.P (Ξ.ξ z):=by
    intro z hz
    exact (hSheet z hz).trans (hCal z hz).symm
  have hθeq:θ=(d:ℝ)^v.val*R.α:=by
    have hv:v.val=j.val*T.p n+i.val:=rfl
    have hrEq:T.q n-r=j.val:=by
      have hj:=j.isLt
      dsimp[r];omega
    dsimp[θ,θ₀]
    rw[if_neg hrpos.ne',hrEq,hv,pow_add]
    rw[Nat.mul_comm (T.p n) j.val]
    ring
  have hTarget':phaseAngle θ=phaseAngle (M.Θ u'):=by rw[hθeq];exact hTarget
  obtain ⟨lshift,hNative⟩:=actual_native_integer_shift_from_physical_pin_ray_for_label
    M hy Ξ.diff Ξ.maps Ξ.period (hGd.comp L.diff' L.maps') (hGm.comp L.maps')
    hNativeSheet hγ hσ hRay hθ u' hTarget' hf0
  obtain ⟨w,hw,hwi,hNear⟩:=A.hNear j
  have hwD:L.T' w∈𝔻:=L.maps' hw
  have hBound₁:dd 0 (f w)≤C+max Calt Cx:=by
    have H:=dd_tri (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hGm hA0))
      (mem_ball_zero_iff.1 (hGm hwD))
    have H':=dd_map hGd hGm (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 hwD)
    change dd 0 (G (L.T' w))≤_
    linarith[hGNear,hNear,H'.trans hNear,le_max_left Calt Cx]
  let Gx:=X.cross.G n i j u'
  have hBound₀:dd 0 (Gx (L.T' w))≤C+max Calt Cx:=by
    have H:=dd_tri (show ‖(0:ℂ)‖<1 by simp)
      (mem_ball_zero_iff.1 (X.cross.hGm n i j u' hA0))
      (mem_ball_zero_iff.1 (X.cross.hGm n i j u' hwD))
    have H':=dd_map (X.cross.hGd n i j u') (X.cross.hGm n i j u')
      (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 hwD)
    have hB:=X.cross.hGnear n i j u'
    linarith[H'.trans hNear,hB,le_max_right Calt Cx]
  have hK:M.D.ψ ''M.B.C⊆𝔻:=(M.D.ψb.mapsTo.mono_left M.B.CD).image_subset
  have hT:∀u:Fin (T.q (n+1)),M.D.ψ '' (M.B.H '' T.K (n+2) (T.child (n+1) v u))⊆M.D.ψ ''M.B.C:=by
    intro u
    rw[←M.B.HC]
    exact image_mono (image_mono (T.child_subset hc (n+1) v u))
  let j₀:Fin (T.q (n+1)):=⟨0,by have:2≤T.q (n+1):=(T.qBound (n+1)).1;omega⟩
  have hBound₀':dd 0 (M.l u' (Ξ.ξ (w+X.shift n i j u')))≤C+max Calt Cx:=by
    exact (congrArg (dd 0) (X.germ n i j u' w hw)).symm.le.trans hBound₀
  have hBound₁':dd 0 (M.l u' (Ξ.ξ (w+lshift)))≤C+max Calt Cx:=by
    rw[←hNative w hw]
    exact hBound₁
  have hBd:=actual_native_outer_two_near_integer_shifts_bound M.ring hK hT
    (p:=M.p) ⟨M.hp.diff,M.hp.maps,M.hp.deriv_ne,M.hp.lift⟩ hδ
    (by positivity : 0≤C+max Calt Cx) (hδBig j₀) Ξ.diff Ξ.maps Ξ.period
    (M.hAcs u') hw (X.shift n i j u') lshift hBound₀' hBound₁'
  let k:ℤ:=lshift-X.shift n i j u'
  refine ⟨k,?_,?_⟩
  · simpa[k] using hBd
  · intro z hz
    refine (hNative z hz).trans (Eq.trans ?_ (X.germ n i j u' _ (add_mem hz k)).symm)
    apply congrArg (M.l u')
    apply congrArg Ξ.ξ
    dsimp[k]
    push_cast
    ring

end GeneralMultibrot.ActualNormalizedFilledEnd
