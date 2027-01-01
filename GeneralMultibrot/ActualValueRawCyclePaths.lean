/- Full actual value-band raw cycle in the existing parent universal
covering mark. It combines the true ordinary degree-d collar, exact
internal raw channel, marked whole-sheet inverse, and physical disk
path limits. The only moved deck is an integer of magnitude ≤d. -/
module
public import GeneralMultibrot.ActualValueCommonMarkedBand
public import GeneralMultibrot.ActualCalibratedRawDiskPaths
public import GeneralMultibrot.ActualPhysicalInverseIterates
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

theorem actual_value_raw_cycle_paths {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(hc:c∈RepellingInfinite d){X W K Y:Set ℂ}
    (L:LittleReturn d c n)(G:ReturnGeom L)(N:CellSystem hd c 1 L X)
    (hW:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)
    (hQ:IsCompact (criticalIter d c ''littleFill L))
    (hQc:IsPreconnected (criticalIter d c ''littleFill L))
    (hQf:IsPreconnected (criticalIter d c ''littleFill L)ᶜ)
    (hQn:(criticalIter d c ''littleFill L).Nontrivial)
    (hQG:criticalIter d c ''littleFill L⊆filledJuliaSet d c)
    (hQW:criticalIter d c ''littleFill L⊆W)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKQ:K⊆criticalIter d c ''littleFill L)
    (ha:N.y∈(criticalIter d c ''littleFill L)\K)
    (hBand:physicalRayBand hd c 1 N.A N.B⊆W)
    {g R₀:ℂ→ℂ}(hgd:DifferentiableOn ℂ g W)(hgi:InjOn g W)(hgb:IsBounded (g ''W))
    (hY:g '' (W\K)⊆Y)(hGe:∀z∈W,R₀ (g z)=z)
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ (g ''K)) θ P h)
    (hpa:g N.y=p 0)(M:BasedPetalMark Y (g '' (criticalIter d c ''littleFill L)) (g ''K) p P h)
    {I:ℂ→ℂ}(hId:DifferentiableOn ℂ I (ball 0 1))(hIm:MapsTo I (ball 0 1) (ball 0 1))(hI0:I 0=0)
    (hRd:DifferentiableOn ℂ (R₀∘p) (ball 0 1))(hRreg:∀z∈ball (0:ℂ) 1,deriv (R₀∘p) z≠0)
    (hBack:∀z∈ball (0:ℂ) 1,(criticalIter d c)^[n] (R₀ (p (I z)))=R₀ (p z))
    {U V α:ℝ}{k:ℤ}(hU:(d:ℝ)^n*U=N.A+k)(hV:(d:ℝ)^n*V=N.B+k)
    (hAU:N.A≤U)(hVB:V≤N.B)(hαU:U<α)(hαV:α<V)
    {u v:ℂ}(hu:u∈criticalIter d c ''littleFill L)(hUL:U∈landingAngles d hd c u)
    (hv:v∈K)(hα:α∈landingAngles d hd c v)(hVfix:(criticalIter d c)^[n] v=v):
    let C:=Icc N.A N.B×ˢIoo (0:ℝ) 1
    let D:ℝ:=(d:ℝ)^n
    let β:=D*α-k
    let w:=fun z:ℝ×ℝ=>physicalStrip hd c (z.2/D,(z.1+k)/D)
    β∈Ioo N.A N.B∧β∈landingAngles d hd c v∧
      ∃j:ℤ,-(d:ℤ)≤j∧j≤0∧∃zret zraw:ℝ×ℝ→ℂ,
      ContinuousOn zret C∧MapsTo zret C (ball 0 1)∧
      (∀z∈C,R₀ (p (zret z))=physicalStrip hd c (z.2,z.1))∧
      (∀z∈C,p (zret z)=g (physicalStrip hd c (z.2,z.1)))∧
      Tendsto (fun t:ℝ=>zret (N.A,t)) (𝓝[>]0) (𝓝 0)∧
      ContinuousOn zraw C∧MapsTo zraw C (ball 0 1)∧
      (∀z∈C,zraw z=M.L.T' (M.L.T (zret z)+j))∧
      (∀z∈C,R₀ (p (zraw z))=physicalStrip hd c (z.2,z.1))∧
      (∀z∈C,R₀ (p (I (zraw z)))=w z)∧
      (∀z∈C,I (zraw z)=zret ((z.1+k)/D,z.2/D))∧
      (M.L.T' (M.L.T 0+j))∈ball (0:ℂ) 1∧
      Tendsto (fun t:ℝ=>zraw (N.A,t)) (𝓝[>]0) (𝓝 (M.L.T' (M.L.T 0+j)))∧
      Tendsto (fun t:ℝ=>(M.L.T (zraw (β,t))).im) (𝓝[>]0) (𝓝 0):=by
  intro C D β w
  have hD:0<D:=by dsimp[D];positivity
  have hβ:N.A<β∧β<N.B:=by
    have h1:=mul_lt_mul_of_pos_left hαU hD
    have h2:=mul_lt_mul_of_pos_left hαV hD
    change (d:ℝ)^n*U<D*α at h1
    change D*α<(d:ℝ)^n*V at h2
    rw[hU] at h1
    rw[hV] at h2
    dsimp[β];exact ⟨by linarith,by linarith⟩
  have hβL:β∈landingAngles d hd c v:=by
    have H:=actual_ray_shift_lands (k:=n) hd hc.1 hα
    rw[hVfix] at H
    simpa only[β,D,sub_eq_add_neg,Int.cast_neg] using landingAngles_add_int H (-k)
  obtain ⟨A,RA,B,hBc,hBm,hBP,J,hJd,hJm,hJe,hJp,hJphys,hRef,hLow,
    ε,hε,hεh,μ,hμc,hμm,hμs,hμp,T,hTd,hTm,hTe,hTp,hLim⟩:=
    actual_value_common_marked_band hd hn hc L G N hW hWs hWb hQ hQc hQf hQn hQG hQW
      hK hKc hKf hKn hKQ ha hBand hgd hgi hgb hY hp E hpa M
  have hJP:∀z∈S A.h,(R₀∘p) (M.L.T' (J z))=A.P z:=by
    intro z hz
    change R₀ (p (M.L.T' (J z)))=A.P z
    rw[hJphys _ hz,hGe _ (A.chart.af.maps hz).1]
  obtain ⟨j,hj,hj0,hCal⟩:=actual_raw_band_calibrated_full_inverse hd hc.1 hQ hQG A RA
    N.gap.2.2.1 N.gapWidth hU hV hAU hVB N.phaseFixed N.gap.1 N.gap.2.1 ha.1 hUL hu
    hBc hBm hBP M.L hJd hJm hJp hJP hRd hRreg hId hIm hI0 hBack hRef
    hε hεh hTd hTm hTe hTp hμm hμp hLim
  obtain ⟨huc,hum,hPhys,hFull,hU0,hULim,hSel,hT⟩:=
    actual_calibrated_raw_disk_paths hd hc.1 A N.gap.2.2.1 hU hV hAU hVB hBc hBm hBP M.L
      hJd hJm hJP hJp hRef hLow hCal ⟨hβ.1.le,hβ.2.le⟩ hβL hv
  let zret:ℝ×ℝ→ℂ:=fun z=>M.L.T' (J (B z))
  let zraw:ℝ×ℝ→ℂ:=fun z=>M.L.T' (J (B z)+j)
  have hRetM:MapsTo zret C (ball 0 1):=fun z hz=>M.L.maps' (hJm (hBm hz))
  have hRetc:ContinuousOn zret C:=M.L.diff'.continuousOn.comp (hJd.continuousOn.comp hBc hBm)
    (fun z hz=>hJm (hBm hz))
  have hRetPhys:∀z∈C,R₀ (p (zret z))=physicalStrip hd c (z.2,z.1):=by
    intro z hz
    exact (hJP _ (hBm hz)).trans (hBP _ hz)
  have hDeck:∀z∈C,zraw z=M.L.T' (M.L.T (zret z)+j):=by
    intro z hz
    dsimp[zraw,zret];rw[M.L.right _ (hJm (hBm hz))]
  have hRetNorm:∀z∈C,p (zret z)=g (physicalStrip hd c (z.2,z.1)):=by
    intro z hz
    change p (M.L.T' (J (B z)))=_
    rw[hJphys _ (hBm hz),hBP _ hz]
  exact ⟨hβ,hβL,j,hj,hj0,zret,zraw,hRetc,hRetM,hRetPhys,hRetNorm,hRef,huc,hum,hDeck,hPhys,hFull,hCal,hU0,hULim,hSel⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
