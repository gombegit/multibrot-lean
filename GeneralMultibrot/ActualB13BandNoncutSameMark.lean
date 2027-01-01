/- The two adjacent raw-cap rays incident to a noncut tip of the
actual Q flower have the SAME real strip mark in the actual common
band, not just the same phase modulo integral translation.
Reconstructed extension; fresh verification required. -/
module
public import GeneralMultibrot.ActualFullBandEndpointOrder
public import GeneralMultibrot.ActualDLReferenceLocalNoncut
public import GeneralMultibrot.CanonicalLandedArcMark
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_completed_ray_simple {d:ℕ}(hd:2≤d){c x:ℂ}(hc:c∈multibrotSet d)
    {a:ℝ}(ha:a∈landingAngles d hd c x):
    InjOn (completedRay hd c a x) (Icc (0:ℝ) 1):=by
  have hL:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>]0) (𝓝 x):=by
    simp only[physicalStrip_eq_angle_ray]
    exact ha
  intro s hs t ht he
  have hS:=completedRay_green hd hc hL s hs.1
  have hT:=completedRay_green hd hc hL t ht.1
  exact hS.symm.trans ((congrArg (greenPotential d c) he).trans hT)

theorem actual_band_ray_phase {d:ℕ}(hd:2≤d){c x:ℂ}{α β a H:ℝ}
    {U Q:Set ℂ}(A:RingCoordinates U Q)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    (hH:0 < H)(ha:a∈Icc α β)
    {V:ℝ×ℝ→ℂ}(hVP:∀z∈Icc α β×ˢIoo 0 H,A.P (V z)=physicalStrip hd c (z.2,z.1))
    {y:ℝ}(hL:Tendsto (fun t:ℝ=>V (a,t)) (𝓝[>]0) (𝓝[S A.h] (y:ℂ))):
    Tendsto (A.theta∘completedRay hd c a x) (𝓝[>]0) (𝓝 (R.axisPhase y)):=by
  refine ((actual_reflected_general_phase R y).comp hL).congr' ?_
  filter_upwards[Ioo_mem_nhdsGT hH] with t ht
  change A.theta (A.P (V (a,t)))=A.theta (completedRay hd c a x t)
  rw[hVP _ ⟨ha,ht⟩]
  simp[completedRay,extendLanding,ht.1]

theorem actual_noncut_common_band_real_mark {d:ℕ}(hd:2≤d){c a v:ℂ}
    (hc:c∈multibrotSet d){U Q:Set ℂ}(hQ:IsCompact Q)(hQG:Q⊆filledJuliaSet d c)
    (A:RingCoordinates U Q)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {α β u w H:ℝ}(hαβ:α < β)(hβ1:β < α+1)(hH:0 < H)
    (hα:α∈landingAngles d hd c a)(hβ:β∈landingAngles d hd c a)(ha:a∈Q)
    (hu:u∈Icc α β)(hw:w∈Icc α β)
    (huL:u∈landingAngles d hd c v)(hwL:w∈landingAngles d hd c v)
    (hv:v∈Q)(hNe:v≠a)(hNC:IsPreconnected (Q\{v}))
    {V:ℝ×ℝ→ℂ}(hVc:ContinuousOn V (Icc α β×ˢIoo 0 H))
    (hVm:MapsTo V (Icc α β×ˢIoo 0 H) (S A.h))
    (hVP:∀z∈Icc α β×ˢIoo 0 H,A.P (V z)=physicalStrip hd c (z.2,z.1)):
    ∃x:ℝ,Tendsto (fun t:ℝ=>V (u,t)) (𝓝[>]0) (𝓝[S A.h] (x:ℂ))∧
      Tendsto (fun t:ℝ=>V (w,t)) (𝓝[>]0) (𝓝[S A.h] (x:ℂ)):=by
  obtain ⟨a₀,x,ha₀,hx,hxa,hax⟩:=actual_full_band_endpoint_order hd hc hQ hQG A R hαβ hβ1
    ⟨hu.1,hu.2⟩ hH hα hβ ha huL hv hVc hVm hVP
  obtain ⟨a₁,y,ha₁,hy,hya,hay⟩:=actual_full_band_endpoint_order hd hc hQ hQG A R hαβ hβ1
    ⟨hw.1,hw.2⟩ hH hα hβ ha hwL hv hVc hVm hVP
  have hAA:a₀=a₁:=Complex.ofReal_injective
    (tendsto_nhds_unique (ha₀.mono_right nhdsWithin_le_nhds) (ha₁.mono_right nhdsWithin_le_nhds))
  subst a₁
  have hPhaseA:=actual_band_ray_phase (x:=a) hd A R hH (left_mem_Icc.2 hαβ.le) hVP ha₀
  have hPhaseX:=actual_band_ray_phase (x:=v) hd A R hH hu hVP hx
  have hPhaseY:=actual_band_ray_phase (x:=v) hd A R hH hw hVP hy
  have hC (b:ℝ)(z:ℂ)(h:b∈landingAngles d hd c z):Continuous (completedRay hd c b z):=by
    apply completedRay_continuous hd hc
    simp only[physicalStrip_eq_angle_ray]
    exact h
  have hZero (b:ℝ)(z:ℂ):completedRay hd c b z 0=z:=by simp[completedRay,extendLanding]
  have hOut (b:ℝ)(z:ℂ):∀t∈Ioc (0:ℝ) 1,completedRay hd c b z t∈Qᶜ:=by
    intro t ht hq
    have H:=greenPotential_zero_of_mem_filled hd (hQG hq)
    rw[show completedRay hd c b z t=physicalStrip hd c (t,b) from by simp[completedRay,extendLanding,ht.1],
      physicalStrip_green hd hc ht.1] at H
    exact ht.1.ne' H
  have hPX: R.axisPhase x ≠ R.axisPhase a₀:=
    actual_landed_arcs_distinct_direction A.exteriorPair (hC u v huL) (hC α a hα)
      (hOut u v) (hOut α a) (R.axisPhase_norm x) (R.axisPhase_norm a₀) hPhaseX hPhaseA
      (by rw[hZero,hZero];exact hNe) hQ
  have hPY: R.axisPhase y ≠ R.axisPhase a₀:=
    actual_landed_arcs_distinct_direction A.exteriorPair (hC w v hwL) (hC α a hα)
      (hOut w v) (hOut α a) (R.axisPhase_norm y) (R.axisPhase_norm a₀) hPhaseY hPhaseA
      (by rw[hZero,hZero];exact hNe) hQ
  have hx' : a₀-1 < x∧x < a₀:=by
    refine ⟨?_,lt_of_le_of_ne hxa (fun e=>hPX (congrArg R.axisPhase e))⟩
    by_contra! h
    have e:a₀=x+1:=by linarith
    exact hPX (R.axisPhase_fibers.2 ⟨1,by simpa using e⟩)
  have hy' : a₀-1 < y∧y < a₀:=by
    refine ⟨?_,lt_of_le_of_ne hya (fun e=>hPY (congrArg R.axisPhase e))⟩
    by_contra! h
    have e:a₀=y+1:=by linarith
    exact hPY (R.axisPhase_fibers.2 ⟨1,by simpa using e⟩)
  have hEq:R.axisPhase x=R.axisPhase y:=
    actual_noncut_locally_simple_access_direction A.exteriorPair hQ hv hNC (hC u v huL)
      (hC w v hwL) (hZero _ _) (hZero _ _) one_pos one_pos (hOut u v) (hOut w v)
      (actual_completed_ray_simple hd hc huL) (actual_completed_ray_simple hd hc hwL)
      (R.axisPhase_norm x) (R.axisPhase_norm y) hPhaseX hPhaseY
  obtain ⟨k,hk⟩:=R.axisPhase_fibers.1 hEq
  have hk1:(k:ℝ) < 1:=by linarith[hx'.1,hy'.2,hk]
  have hk0:(-1:ℝ) < k:=by linarith[hx'.2,hy'.1,hk]
  have hk1':k < 1:=by exact_mod_cast hk1
  have hk0':-1 < k:=by exact_mod_cast hk0
  have hZ:k=0:=by omega
  have hXY:y=x:=by simpa[hZ] using hk
  exact ⟨x,hx,hXY ▸ hy⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
