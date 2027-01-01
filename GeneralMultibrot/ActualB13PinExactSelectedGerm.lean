/- SOURCE ONLY. Exact integer identification on the actual chosen
outer ray, not equality of an arbitrary finite-sheet endpoint.
Both universal lifts actually approach the same disk basepoint
along the same positively parametrized physical ray. The integer
comes from the one-hole ring fiber at one *actual* common point;
the exact germ then extends by local lift uniqueness. -/
module
public import GeneralMultibrot.ActualB13ActualTuplePinSquaresSheet
public import GeneralMultibrot.ActualB13AuxiliaryFilledCapPin
public import GeneralMultibrot.ActualB8OwnRingCalibration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle)
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000
local notation "𝔻" => ball (0:ℂ) 1

/-- The local cap relation with the true positive ray parameter
retained. The two continuous normalized approaches, not merely
their limit labels, are pinned in the actual cap neighborhood. -/
theorem actual_B13_pin_scaled_ray_near {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d){Y K:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (hx:x∈K){Z:Set ℂ}{p:ℂ→ℂ}(hp:UnboundedCuspTheory.Univ Z p)(hZD:Z⊆𝔻)
    {v:ℂ}(hv:v∈𝔻)(hpa:p v=D.ψ (A.H x))
    {θ:ℝ}(hθ:θ∈landingAngles d hd c x){g:ℝ→ℂ}{σ:ℝ→ℝ}
    (hσ:Tendsto σ (𝓝[>]0) (𝓝[>]0))
    (hg:Tendsto g (𝓝[>]0) (𝓝 v))
    (hRel:∀ᶠ t in 𝓝[>]0,g t∈𝔻∧A.Q (D.φ (p (g t)))=physicalStrip hd c (σ t,θ)):
    ∀ᶠ t in 𝓝[>]0,p (g t)=D.ψ (A.H (physicalStrip hd c (σ t,θ))) :=by
  let J:=D.ψ∘A.H
  let R:=A.Q∘D.φ
  obtain ⟨hJc,hJm,hJp,_,_⟩:=actual_auxiliary_filled_cap_pin A D
  obtain ⟨hPd,hPreg⟩:=actual_normalized_filled_projection_regular A D
  have hP0:p v∈𝔻:=hZD (hp.maps hv)
  have hPReg:deriv R (p v)≠0:=hPreg _ hP0
  obtain ⟨r,hr,_,hInj⟩:=ActualMotionBersDifferential.inj_near isOpen_ball hPd hP0 hPReg
  have hL₀:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 x):=by
    simp only[physicalStrip_eq_angle_ray];exact hθ
  have hL:Tendsto (fun t=>physicalStrip hd c (σ t,θ)) (𝓝[>]0) (𝓝 x):=hL₀.comp hσ
  have hPJ:Tendsto (p∘g) (𝓝[>]0) (𝓝 (p v)):=
    ((hp.diff.differentiableAt (isOpen_ball.mem_nhds hv)).continuousAt.tendsto.comp hg)
  have hJx:Tendsto (J∘fun t=>physicalStrip hd c (σ t,θ)) (𝓝[>]0) (𝓝 (p v)):=by
    rw[hpa]
    exact ((hJc.continuousAt (A.Vjordan.isOpen.mem_nhds (A.KV hx))).tendsto.comp hL)
  filter_upwards[hRel,hPJ.eventually (ball_mem_nhds _ hr),hJx.eventually (ball_mem_nhds _ hr),
    hL.eventually (A.Vjordan.isOpen.mem_nhds (A.KV hx))] with t ht hpB hJB htV
  exact hInj hpB hJB (ht.2.trans (hJp _ htV).symm)

theorem actual_B13_pin_exact_selected_germ
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))
    {G:ℂ→ℂ}(hGd:DifferentiableOn ℂ G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    (hSheet:∀z∈S ((V.W n i).childH j),
      (V.W (n+1) (T.child n i j)).p (G (((V.W n i).g j).T' z))=
      (V.W (n+1) (T.child n i j)).R.P ((X.cross.τ n i j).T z))
    {ζ:ℝ→ℂ}(hζ:∀ᶠ t in 𝓝[>] (0:ℝ),ζ t∈S ((V.W n i).childH j))
    (hLand:Tendsto (fun t=>G (((V.W n i).g j).T' (ζ t))) (𝓝[>] (0:ℝ)) (𝓝 0))
    {σ:ℝ→ℝ}{θ:ℝ}(hσ:Tendsto σ (𝓝[>]0) (𝓝[>]0))
    (hθ:θ∈landingAngles d hd c ((criticalIter d c)^[(T.child n i j).val] (T.cell (n+2)).y))
    (hPhys:∀ᶠ t in 𝓝[>] (0:ℝ),
      (V.W (n+1) (T.child n i j)).Φ (G (((V.W n i).g j).T' (ζ t)))=
        physicalStrip hd c (σ t,θ)):
    let M:=(V.full (n+1) (T.child n i j)).data.outer
    let J:=X.link n i j
    ∃u:Fin (T.q (n+1)),∃k:ℤ,
      phaseAngle θ=phaseAngle (M.Θ u)∧
      ∀z∈S ((V.W n i).childH j),G (((V.W n i).g j).T' z)=M.l u (J.ξ (z+k)):=by
  intro M J
  let A:=V.W n i
  let k:=T.child n i j
  let N:=V.W (n+1) k
  let L:=A.g j
  let x:=(criticalIter d c)^[k.val] (T.cell (n+2)).y
  let g:=fun t:ℝ=>G (L.T' (ζ t))
  have hx:x∈T.K (n+1) k:=(GeneralMultibrot.ActualPhaseAFlowerGrowth.actual_state_next_flowers hd (T.qBound (n+1)).1 hc (T.yPeriod (n+1))
    (show (0:ℝ)<1 by norm_num) (T.L (n+1)) (T.L (n+2)) (T.G (n+1)) (T.G (n+2))
    (T.cell (n+1)) (T.cell (n+2)) (T.nest (n+1)) k).2.2.1
  have hpa:N.p 0=N.D.ψ (N.A.H x):=(V.full (n+1) k).data.hp0
  have hRel:∀ᶠ t in 𝓝[>]0,g t∈𝔻∧N.A.Q (N.D.φ (N.p (g t)))=physicalStrip hd c (σ t,θ):=by
    filter_upwards[hζ,hPhys] with t ht h
    exact ⟨hGm (L.maps' ht),h⟩
  have hNorm:=actual_B13_pin_scaled_ray_near hd hc.1 N.A N.D hx N.cover sdiff_subset
    (show (0:ℂ)∈𝔻 from by simp) hpa hθ hσ hLand hRel
  obtain ⟨u,hu⟩:=M.hCov θ hθ
  have hL:OuterAccessLift M.p M.ring.P M.ring.h (M.D.ψ∘M.B.H∘landedPhysicalRay hd c x θ) (M.l u):=by
    rw[actual_landed_physical_ray_same_phase hd (c:=c) (a:=x) hu]
    exact M.hAcs u
  obtain ⟨ε,hε,e,_,he,he0⟩:=hL.arc
  obtain ⟨O,hOo,hO0,hOi⟩:=N.cover.inj_near (by simp:‖(0:ℂ)‖<1)
  have hNearG:∀ᶠ t in 𝓝[>]0,g t∈O:=hLand.eventually (hOo.mem_nhds hO0)
  have hNearL:∀ᶠ t in 𝓝[>]0,M.l u (e (σ t))∈O:=(he0.comp hσ).eventually (hOo.mem_nhds hO0)
  have hCal:∀z∈S (A.childH j),M.ring.P (J.ξ z)=N.R.P ((X.cross.τ n i j).T z):=
    actual_calibrated_child_own_ring N.A N.D N.R M.ring N.hR N.hProj
      (A.childEnd j).af.h_pos (X.cross.τ n i j) J.diff J.maps J.low J.physical
  have hT:∀ᶠ t in 𝓝[>]0,σ t∈Ioo 0 ε:=hσ (Ioo_mem_nhdsGT hε)
  obtain ⟨t,htζ,htσ,htG,htL,htP⟩:=
    (show ∀ᶠ t in 𝓝[>]0,ζ t∈S (A.childH j)∧σ t∈Ioo 0 ε∧g t∈O∧
      M.l u (e (σ t))∈O∧N.p (g t)=N.D.ψ (N.A.H (physicalStrip hd c (σ t,θ))) from by
      filter_upwards[hζ,hT,hNearG,hNearL,hNorm] with t a b c d e;exact ⟨a,b,c,d,e⟩).exists
  have heS:e (σ t)∈S M.ring.h:=(he _ htσ).1
  have hEproj:M.ring.P (e (σ t))=N.p (g t):=by
    rw[(he _ htσ).2,htP]
    change N.D.ψ (N.A.H (landedPhysicalRay hd c x θ (σ t)))=_
    simp[landedPhysicalRay,ne_of_gt htσ.1]
  have hSame:g t=M.l u (e (σ t)):=hOi htG htL ((hL.proj _ heS).trans hEproj).symm
  have hJproj:M.ring.P (J.ξ (ζ t))=M.ring.P (e (σ t)):=by
    rw[hCal _ htζ,hEproj,←hSheet _ htζ]
  obtain ⟨ell,hell⟩:=M.ring.fibers _ (J.maps htζ) _ heS hJproj
  let l:=fun z:ℂ=>M.l u (J.ξ (z+ell))
  have hShift:MapsTo (fun z:ℂ=>z+ell) (S (A.childH j)) (S (A.childH j)):=fun z hz=>add_mem hz ell
  have hld:DifferentiableOn ℂ l (S (A.childH j)):=(hL.holo.comp J.diff J.maps).comp (by fun_prop) hShift
  have hlm:MapsTo l (S (A.childH j)) 𝔻:=(hL.maps.comp J.maps).comp hShift
  have hProj:∀z∈S (A.childH j),N.p (G (L.T' z))=N.p (l z):=by
    intro z hz
    change N.p (G (L.T' z))=M.p (M.l u (J.ξ (z+ell)))
    rw[hSheet _ hz,hL.proj _ (J.maps (hShift hz)),hCal _ (hShift hz),ActualDLRealAttachment.actual_nested_lift_period_int (X.cross.τ n i j).per z hz ell]
    exact (N.R.chart.af.per (by rw[N.hR];exact (X.cross.τ n i j).m hz) ell).symm
  have hPin:G (L.T' (ζ t))=l (ζ t):=by
    change g t=M.l u (J.ξ (ζ t+ell))
    rw[ActualDLRealAttachment.actual_nested_lift_period_int J.period _ htζ ell,←hell]
    exact hSame
  exact ⟨u,ell,hu,local_lift_eq (q:=N.p) (convex_S _).isPreconnected
    (hGd.continuousOn.comp L.diff'.continuousOn L.maps') hld.continuousOn
    (fun z hz=>N.cover.inj_near (mem_ball_zero_iff.1 (hGm (L.maps' hz)))) hProj htζ hPin⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
