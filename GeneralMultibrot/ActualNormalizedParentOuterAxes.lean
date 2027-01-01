/- Every actual dividing-point external access of the genuine
normalized parent, in its one finite invariant angle family, now
has a uniformly near-anchor lifted outer peripheral axis in the
SAME normalized child complement and genuine Dyn. -/
module
public import GeneralMultibrot.ActualPhaseAParentChildAxes
public import GeneralMultibrot.ActualPhysicalOuterAccessReturn
public import GeneralMultibrot.ActualOuterAxisDeck
public import GeneralMultibrot.ActualOuterFunnelUniformHeight
public import GeneralMultibrot.ActualOuterAxesUniform
public import GeneralMultibrot.ActualOuterDiskHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

theorem actual_normalized_parent_outer_axes {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {δ r c₀ k:ℝ}(hδ:0<δ)(hr:0<r)(hr1:r<1)(hc₀:0<c₀)(hc₀1:c₀≤1/2)(hk:0<k)(hk1:k<1):
    ∃C:ℝ,0<C∧∀{p:ℕ}{c a b:ℂ}(hc:c∈multibrotSet d){Y Y' K K':Set ℂ}
      (A:FilledEnd Y K)(B:FilledEnd Y' K')(hK:K'⊆K)
      (hKc:IsPreconnected K')(hKn:K'.Nontrivial)(hKg:K'⊆filledJuliaSet d c)
      (J:NestedInclusion A B)(R:MarkedReturn A B ((criticalIter d c)^[p]) d)
      (ha:a∈K')(haF:(criticalIter d c)^[p] a=a)(hb:b∈K')(hFb:(criticalIter d c)^[p] b∈K')
      (D₁:DiskCoordinates A.D (A.H b))(D₂:DiskCoordinates B.D (B.H (((criticalIter d c)^[p]) b)))
      (hPow:∀z∈ball (0:ℂ) 1,D₂.ψ (R.G (D₁.φ z))=z^d)
      (T:Fin q→Set ℂ)(hTK:∀i,T i⊆K')(hTc:∀i,IsCompact (T i))
      {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
      (Θ:Fin q→ℝ)(next:Fin q→Fin q)(hΘ:∀i,Θ i∈landingAngles d hd c a)
      (hNext:∀i,phaseAngle ((d:ℝ)^p*Θ i)=phaseAngle (Θ (next i))),
      let Z:=fun i=>D₂.ψ '' (B.H '' T i)
      let K₀:=D₂.ψ '' (B.H '' K')
      let X:=ball (0:ℂ) 1\⋃j,Z j
      ∀(S₀:Sys X (physicalF (ball (0:ℂ) 1) Z) P h)
        (hOnto:∀t>0,∃O∈outerF (ball (0:ℂ) 1),O∩X⊆P none '' S (min t (h none)))
        (hSize:∀j,Z j⊆closedBall (0:ℂ) r∧δ≤Metric.diam (Z j))
        (iCrit:Fin q)(h0Z:(0:ℂ)∈Z iCrit)
        {pC:ℂ→ℂ}(hpC:Univ X pC)(hpC0:pC 0=D₂.ψ (B.H a)){m H:ℝ}
        (Dyn:BushMiddleDynamics d Z P h pC (D₂.ψ∘J.G∘D₁.φ) (D₁.ψ (A.H a)) m H c₀ k),
      (-Real.log r/(2*Real.pi)≤h none ∧ h none≤8*Real.pi*(1+δ/2)^2/(δ/2)^2)∧
      ∃Q:RingCoordinates (ball (0:ℂ) 1) K₀,Q.h=B.h∧
        ∃L:Fin q→ActualLiftedEnd pC (P none) (h none),∃l:Fin q→ℂ→ℂ,∃Λ:ℂ→ℂ,
          DifferentiableOn ℂ Λ (S Q.h)∧MapsTo Λ (S Q.h) (S (h none))∧
          (∀z∈S Q.h,P none (Λ z)=Q.P z)∧(∀z∈S Q.h,Λ (z+1)=Λ z-1)∧
          (∀i,OuterAccessLift pC Q.P Q.h (D₂.ψ∘B.H∘landedPhysicalRay hd c a (Θ i)) (l i))∧
          (∀i,∀z∈S Q.h,(L i).T' (Λ z)=l i z)∧
          (∀i,∃w∈S (h none),w.im=h none/2∧dd 0 ((L i).T' w)<C):=by
  let m₀:ℝ:=-Real.log r/(2*π)
  let H₀:ℝ:=8*π*(1+δ/2)^2/(δ/2)^2
  have hm₀:0<m₀:=div_pos (neg_pos.2 (Real.log_neg hr hr1)) (by positivity)
  have hH₀:0<H₀:=by dsimp[H₀];positivity
  obtain ⟨C,hC,hAxes⟩:=actual_outer_axes_uniform (d:=d) hm₀ hH₀ hc₀ hc₀1 hk hk1
  refine ⟨C,hC,?_⟩
  intro p c a b hc Y Y' K K' A B hK hKc hKn hKg J R ha haF hb hFb D₁ D₂ hPow T hTK hTc
    P h Θ next hΘ hNext Z K₀ X S₀ hOnto hSize iCrit h0Z pC hpC hpC0 m H Dyn
  have hCap:B.H (((criticalIter d c)^[p]) b)∈B.C:=B.HC ▸ mem_image_of_mem _ hFb
  obtain ⟨Q₀,hQh,hK₀c,hK₀conn,hK₀n,hK₀sub,hK₀0⟩:=actual_normalized_filled_end B hKc hKn hCap D₂
  have hEq:D₂.ψ '' B.C=K₀:=by rw[←B.HC]
  let Q:RingCoordinates (ball (0:ℂ) 1) K₀:=hEq ▸ Q₀
  have hCastHeight {U V:Set ℂ}(e:U=V)(Q:RingCoordinates (ball (0:ℂ) 1) U):
      (e ▸ Q : RingCoordinates (ball (0:ℂ) 1) V).h=Q.h:=by subst V;rfl
  have hQeq:Q.h=B.h:=(hCastHeight hEq Q₀).trans hQh
  have hKC:IsCompact K₀:=hEq ▸ hK₀c
  have hKD:K₀⊆ball (0:ℂ) 1:=hEq ▸ hK₀sub
  have hZK:∀i,Z i⊆K₀:=fun i=>image_mono (image_mono (hTK i))
  have hXY:ball (0:ℂ) 1\K₀⊆X:=sdiff_subset_sdiff_right (iUnion_subset hZK)
  have hY:X⊆ball (0:ℂ) 1:=sdiff_subset
  obtain ⟨Λ,hΛd,hΛm,hΛe,hΛp⟩:=actual_parent_ring_outer_transport isOpen_ball isBounded_ball
    hKC hKD hY hXY Q (S₀.af none) hOnto
  have hZc:∀j,IsCompact (Z j):=by
    intro j
    have hC:IsCompact (B.H '' T j):=(hTc j).image B.H.continuous
    exact hC.image_of_continuousOn (D₂.ψd.continuousOn.mono (fun z hz=>B.CD
      (B.HC ▸ image_mono (hTK j) hz)))
  have hXopen:IsOpen X:=isOpen_ball.sdiff (isCompact_iUnion hZc).isClosed
  have hκ i:∃l,OuterAccessLift pC Q.P Q.h (D₂.ψ∘B.H∘landedPhysicalRay hd c a (Θ i)) l:=by
    let κ:=D₂.ψ∘B.H∘landedPhysicalRay hd c a (Θ i)
    obtain ⟨ε,hε,hκc,hκ0,hκm⟩:=actual_normalized_physical_outer_access hd hc B hKg ha D₂ (hΘ i)
    have hκX:MapsTo κ (Ico 0 ε) X:=by
      intro t ht
      rcases ht.1.eq_or_lt with rfl|hp
      · change (D₂.ψ∘B.H∘landedPhysicalRay hd c a (Θ i)) 0∈X
        rw[hκ0,←hpC0];exact hpC.maps (mem_ball_self one_pos)
      · exact hXY (hκm ⟨hp,ht.2⟩)
    exact actual_outer_access_lift_exists hpC hXopen (isOpen_ball.sdiff hKC.isClosed)
      hXY Q.chart.af hε hκc hκX hκm (hpC0.trans hκ0.symm)
  choose l hl using hκ
  choose L hL using fun i=>actual_outer_access_factor hpC (S₀.af none) Q.chart.af.h_pos hΛd hΛm hΛe (hl i)
  have h0X:(0:ℂ)∉X:=fun H=>H.2 (mem_iUnion.2 ⟨iCrit,h0Z⟩)
  have ha' : D₁.ψ (A.H a)≠0:=by
    intro he
    have hG:=Dyn.power 0 (mem_ball_self one_pos)
    rw[Dyn.Vzero,he,zero_pow (by omega:d≠0)] at hG
    exact h0X (hG ▸ hpC.maps (mem_ball_self one_pos))
  have hvM:MapsTo Dyn.V (ball (0:ℂ) 1) (ball 0 1):=by
    intro z hz
    have hV:(Dyn.V z)^d∈ball (0:ℂ) 1:=(Dyn.Vmaps hz).1
    apply mem_ball_zero_iff.2
    by_contra! hn
    exact not_lt_of_ge (one_le_pow₀ hn) (by rw[←norm_pow];exact mem_ball_zero_iff.1 hV)
  obtain ⟨h0K,hfd,hf0,hSimple,hUnique,hForward⟩:=actual_normalized_parent_outer_geometry
    (show 0<d by omega) A B hK J R hb hFb D₁ D₂ hPow
  have hDeck:∀i,∀z∈S (h none),Dyn.G ((L (next i)).T' (z+(d:ℂ)))=
      (L i).T' ((L i).T (Dyn.G ((L (next i)).T' z))+1):=by
    intro i
    obtain ⟨ε,hε,hxc,hx0,hσ,hPhys⟩:=actual_physical_normalized_access_return hd hc A B hK J R ha haF
      D₁ D₂ hPow (hΘ i) (hNext i)
    obtain ⟨Φ,hΦd,hΦm,hΦstep,hΦp⟩:=actual_outer_access_return_step (show 0<d by omega) hpC Q h0K hXY
      ha' Dyn.Vdiff Dyn.Vzero hvM Dyn.Gdiff Dyn.Gmaps Dyn.Gzero Dyn.power Dyn.compose hfd hf0 hSimple hUnique
      hForward (hl i) (hl (next i)) hε hxc hx0 hσ hPhys
    exact actual_outer_axis_deck (show 0<d by omega) Q h0K hpC (S₀.af none) h0X Dyn.Vdiff Dyn.Gdiff Dyn.Gmaps
      Dyn.power Dyn.compose hΛm hΛp (hl i) (hl (next i)) (L i) (L (next i)) (hL i) (hL (next i)) hΦm hΦstep hΦp
  have hmOut:m₀≤h none:=actual_outer_disk_peripheral_height hr hr1
    ⟨0,mem_iUnion.2 ⟨iCrit,h0Z⟩⟩ (iUnion_subset fun j=>(hSize j).1) (S₀.af none) hOnto
  have hPair:∃a'∈Z iCrit,∃b'∈Z iCrit,δ/2≤dist a' b':=by
    by_contra! H
    have Hdist:Metric.diam (Z iCrit)≤δ/2:=Metric.diam_le_of_forall_dist_le (by positivity)
      (fun a ha b hb=>(H a ha b hb).le)
    linarith [(hSize iCrit).2]
  obtain ⟨a',ha',b',hb',hPair⟩:=hPair
  have hLogs:∀v∈({a',b'}:Set ℂ),∃l:ℂ→ℂ,DifferentiableOn ℂ l (S (h none))∧
      (∀z∈S (h none),exp (l z)=P none z-v)∧(∀z∈S (h none),l (z+1)=l z+2*Real.pi*I):=by
    intro v hv
    have hvZ:v∈Z iCrit:=by rcases hv with h|h;exact h.symm ▸ ha';exact h.symm ▸ hb'
    exact actual_outer_funnel_marked_log Q (S₀.af none) (hZK _ hvZ)
      (fun H=>H.2 (mem_iUnion.2 ⟨iCrit,hvZ⟩)) hΛd hΛm hΛe hΛp
  have hHOut:h none≤H₀:=actual_outer_funnel_uniform_height S₀ none hY (half_pos hδ) hPair hLogs
  exact ⟨⟨hmOut,hHOut⟩,Q,hQeq,L,l,Λ,hΛd,hΛm,hΛe,hΛp,hl,hL,
    hAxes (by omega) next S₀ hpC none ⟨hmOut,hHOut⟩ L Dyn.Gdiff Dyn.Gmaps Dyn.Gzero Dyn.contraction Dyn.anchors hDeck⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
