/- SOURCE ONLY. Exact arbitrary phase disk comparison from one
retained beta cross and the corresponding literal raw return.
No assertion about integer deck class of unrelated choices. -/
module
public import GeneralMultibrot.ActualB13RetainedPhysicalPinLimits
public import GeneralMultibrot.ActualB13LongBasedInversePairKept
public import GeneralMultibrot.ActualB13RetainedBetaCrossOnce
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_B13_retained_pin_square_kept_at_phase {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))
    {G₀ Dₛ:ℂ→ℂ}{zret zraw:ℝ→ℂ}{θ:ℝ}{σ:ℝ→ℝ}
    (hGd:DifferentiableOn ℂ G₀ 𝔻)(hGm:MapsTo G₀ 𝔻 𝔻)
    (hDd:DifferentiableOn ℂ Dₛ 𝔻)(hDm:MapsTo Dₛ 𝔻 𝔻)
    (hret:∀ᶠ t in 𝓝[>] (0:ℝ),zret t∈𝔻)
    (hRaw:∀ᶠ t in 𝓝[>] (0:ℝ),Dₛ (zret t)=zraw t)
    (hG₀Low:Tendsto (fun t=>G₀ (zret t)) (𝓝[>] (0:ℝ)) (𝓝 0)):
    let i₀:Fin (T.p n):=⟨0,T.p_pos n⟩
    let k:=T.child n i j
    let k₀:Fin (T.p (n+1)):=⟨0,T.p_pos (n+1)⟩
    let I:=(V.full n i₀).data.Dyn.G
    let f:=criticalIter d c
    let Φ₀:=(V.W n i₀).Φ
    let Ψ₀:=(V.W (n+1) k₀).Φ
    let A:=V.W n i
    let N:=V.W (n+1) k
    let y:=(T.cell (n+2)).y
    let r:=T.q n-j.val
    (∀z∈𝔻,Φ₀ (Dₛ z)=Φ₀ z)→
    (∀z∈𝔻,Ψ₀ (G₀ z)=Φ₀ z)→
    (∀ᶠ t in 𝓝[>] (0:ℝ),Φ₀ ((I^[r]) (zraw t))=physicalStrip hd c (σ t,θ))→
    θ∈landingAngles d hd c (f^[j.val*T.p n] y)→
    Tendsto σ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ))→
    ∃J J' G Sshort:ℂ→ℂ,
      DifferentiableOn ℂ J 𝔻∧MapsTo J 𝔻 𝔻∧J 0=0∧
      DifferentiableOn ℂ J' 𝔻∧MapsTo J' 𝔻 𝔻∧J' 0=0∧
      DifferentiableOn ℂ Sshort 𝔻∧MapsTo Sshort 𝔻 𝔻∧Sshort 0=0∧
      J=Sshort∘(I^[r-1])∧
      (∀z∈𝔻,f^[T.p n-i.val] (A.Φ (Sshort z))=Φ₀ z)∧
      (∀z∈𝔻,A.Φ (J z)=f^[i.val] (Φ₀ ((I^[r]) z)))∧
      (∀z∈𝔻,f^[T.p (n+1)-k.val] (A.Φ (J z))=Φ₀ z)∧
      (∀z∈𝔻,f^[T.p (n+1)-k.val] (N.Φ (J' z))=Ψ₀ z)∧
      DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧
      (∀z∈𝔻,N.Φ (G z)=A.Φ z)∧
      EqOn (G∘J∘Dₛ) (J'∘G₀) 𝔻:=by
  intro i₀ k k₀ I f Φ₀ Ψ₀ A N y r hD hG₀ hRay hAngle hσ
  let t:=T.p (n+1)-k.val
  let F:=f^[t]
  obtain ⟨J,J',Sshort,hJd,hJm,hJ0,hJ'd,hJ'm,hJ'0,hSd,hSm,hS0,hJS,hS,hForward,hJ,hJ'⟩:=
    actual_B13_retained_long_based_inverse_pair_kept V n i j
  have hFd:Differentiable ℂ F:=iterate_holo d c t
  have hReg:deriv F (f^[k.val] y)≠0:=actual_B13_retained_long_return_regular hc n k
  have hParentLow:Tendsto (fun s=>A.Φ (J (Dₛ (zret s))))
      (𝓝[>] (0:ℝ)) (𝓝 (f^[k.val] y)):=
    actual_B13_retained_parent_low_from_round hd (T.qBound n).1
      hForward hret hDm hRaw hRay hAngle hσ
  have hChildLow:=actual_B13_retained_child_low_from_Gzero V n k hJ'd hJ'0 hG₀Low
  have he:∀ᶠ s in 𝓝[>] (0:ℝ),F (A.Φ (J (Dₛ (zret s))))=F (N.Φ (J' (G₀ (zret s)))):=by
    filter_upwards[hret] with s hs
    exact (hJ _ (hDm hs)).trans ((hD _ hs).trans ((hJ' _ (hGm hs)).trans (hG₀ _ hs)).symm)
  have hPin:=actual_B13_eventual_physical_pin hFd hReg hParentLow hChildLow he
  have hσpos:∀ᶠ s in 𝓝[>] (0:ℝ),0<σ s:=hσ.eventually self_mem_nhdsWithin
  have hKbase:littleFill (T.L (n+2))⊆filledJuliaSet d c:=fun z hz=>
    littleCycle_subset_filled (T.p_pos (n+2)) (T.L (n+2)) (mem_littleCycle.2 ⟨0,T.p_pos (n+2),z,hz,by simp⟩)
  have hMap:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    change z∈f⁻¹' filledJuliaSet d c
    exact (preimage_filledJuliaSet hd c).symm ▸ hz
  have hK:T.K (n+1) k ⊆ filledJuliaSet d c:=by
    intro z hz
    obtain ⟨u,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact (hMap.iterate _) (hKbase hw)
  let Outer:={v:ℂ | N.p v∈𝔻\N.D.ψ ''N.A.C}
  have hOuter:∀ᶠ s in 𝓝[>] (0:ℝ),J' (G₀ (zret s))∈Outer:=by
    filter_upwards[hret,hRaw,hRay,hPin,hσpos] with s hs hraw hray hpin hpos
    have hPhys:A.Φ (J (Dₛ (zret s)))=f^[i.val] (physicalStrip hd c (σ s,θ)):=by
      refine (hForward _ (hDm hs)).trans ?_
      rw[hraw]
      exact congrArg (f^[i.val]) hray
    have hPos:0<greenPotential d c (N.Φ (J' (G₀ (zret s)))):=by
      rw[←hpin,hPhys,physicalStrip_iterate hd hc.1 hpos i.val,physicalStrip_green hd hc.1 (by positivity)]
      positivity
    have hv:N.p (J' (G₀ (zret s)))∈𝔻:= (N.cover.maps (hJ'm (hGm hs))).1
    exact actual_B13_positive_physical_pin_in_outer_ring hd N.A N.D hK hv hPos
  have hpp:GeneralMultibrot.CanonicalHyperbolic.Univ A.Ω A.p:=
    ⟨A.cover.diff,A.cover.maps,A.cover.deriv_ne,A.cover.lift⟩
  have hp₀:GeneralMultibrot.CanonicalHyperbolic.Univ (V.W n i₀).Ω (V.W n i₀).p:=
    ⟨(V.W n i₀).cover.diff,(V.W n i₀).cover.maps,(V.W n i₀).cover.deriv_ne,(V.W n i₀).cover.lift⟩
  have hp₁:GeneralMultibrot.CanonicalHyperbolic.Univ N.Ω N.p:=
    ⟨N.cover.diff,N.cover.maps,N.cover.deriv_ne,N.cover.lift⟩
  obtain ⟨hΦ₀d,hΦ₀reg⟩:=actual_filled_projection_regular (V.W n i₀).A (V.W n i₀).D hp₀ sdiff_subset
  obtain ⟨hAd,_⟩:=actual_filled_projection_regular A.A A.D hpp sdiff_subset
  obtain ⟨hNd,_⟩:=actual_filled_projection_regular N.A N.D hp₁ sdiff_subset
  let V₀:=(ActualOldStarCells.outer d c 1)ᶜ
  have hGeo:=actual_state_next_flowers hd (T.qBound n).1 hc (T.yPeriod n) (show (0:ℝ)<1 by norm_num)
    (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1)) (T.cell n) (T.cell (n+1)) (T.nest n)
  have hDis:Pairwise (Disjoint on (T.K n)):=fun i j hij=>
    ((T.cell n).disjoint hij).mono (hGeo i).2.2.2.2.2.2 (hGeo j).2.2.2.2.2.2
  have hBV:∀u,T.K n u⊆V₀:=by
    intro u z hz
    obtain ⟨l,w,hw,rfl⟩:=mem_iUnion.1 hz
    have hw':w∈filledJuliaSet d c:=littleCycle_subset_filled (T.p_pos (n+1)) (T.L (n+1))
      (mem_littleCycle.2 ⟨0,T.p_pos (n+1),w,hw,by simp⟩)
    have H:=greenPotential_zero_of_mem_filled hd ((hMap.iterate (l.val*T.p n+u.val+1)) hw')
    change ¬1≤greenPotential d c ((criticalIter d c)^[l.val*T.p n+u.val+1] w)
    rw[H];norm_num
  have hAm:MapsTo A.Φ 𝔻 (flowerComplement (p:=T.p (n+1)) (q:=T.q (n+1)) (T.L (n+2)) 1):=
    (actual_normalized_parent_projection_global_gap (T.K n) (T.K (n+1))
      (T.child_subset hc n) hDis i A.A A.D hBV).comp A.cover.maps
  have hProvider:∀u∈𝔻,∀v∈𝔻,v∈Outer→A.Φ u=N.Φ v→
      ∃G:ℂ→ℂ,DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧G u=v∧∀z∈𝔻,N.Φ (G z)=A.Φ z:=by
    intro u hu v hv hRing hEq
    obtain ⟨G,hGd',hGm',hGu,hG',_⟩:=actual_marked_cross_disk_lift N.A N.D
      (fun l=>T.K (n+2) (T.child (n+1) k l)) (T.child_subset hc (n+1) k)
      N.cover N.R N.hR N.hProj hAd hAm hu hv hRing hEq
    exact ⟨G,hGd',hGm',hGu,hG'⟩
  obtain ⟨G,hGd',hGm',hG',hSquare⟩:=actual_B13_retained_round_from_single_physical_pin
    hFd hReg hΦ₀d hΦ₀reg hNd hJd hJm hJ'd hJ'm hDd hDm hGd hGm
    hJ hJ' hD hG₀ hret hParentLow hChildLow hOuter hProvider
  exact ⟨J,J',G,Sshort,hJd,hJm,hJ0,hJ'd,hJ'm,hJ'0,hSd,hSm,hS0,hJS,hS,hForward,hJ,hJ',hGd',hGm',hG',hSquare⟩
end GeneralMultibrot.ActualNormalizedFilledEnd
