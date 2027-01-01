/- The actual filled-return counterpart of the one-bush middle
contraction: degree-d proper disk power, genuine nonproper inclusion,
literal child-cycle and complete outer/inner annular ends imply ONE
globally defined marked inverse-composition map with uniform strict
derivative contraction on the entire projected geodesic middle.
Its hypotheses retain the genuine normalized physical pair and
all actual children; no preassigned thick-core hypothesis remains. -/
module
public import GeneralMultibrot.ActualNormalizedTargetMiddleCollars
public import GeneralMultibrot.ActualFilledPowerMiddleContraction
public import GeneralMultibrot.ActualFilledInverseComposition
public import GeneralMultibrot.ActualUnitDiskPowerCover
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_normalized_filled_middle_map {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {B L r δ:ℝ}(hB:0<B)(hL0:0≤L)(hr:0<r)(hr1:r<1)(hδ:0<δ)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃k:ℝ,0<k∧k<1∧∀(Y Z:Fin q→Set ℂ)(b:Fin q→ℂ)
      (hYc:∀i,IsCompact (Y i))(hYconn:∀i,IsPreconnected (Y i))(hYn:∀i,(Y i).Nontrivial)
      (hYb:∀i,b i∈Y i)(hYD:∀i,Y i⊆ball (0:ℂ) 1)
      (hZc:∀i,IsCompact (Z i))(hZconn:∀i,IsPreconnected (Z i))
      (hZf:∀i,IsPreconnected (Z i)ᶜ)(hZn:∀i,(Z i).Nontrivial)
      (hZd:Pairwise (Disjoint on Z))(hZr:∀i,Z i⊆closedBall (0:ℂ) r)
      (hDiam:∀i,δ≤Metric.diam (Z i))
      (next:Fin q→Fin q)(hNext:Injective next)(hMap:∀i,MapsTo (fun z:ℂ=>z^d) (Y i) (Z (next i)))
      (iCrit:Fin q)(hCrit:(0:ℂ)∈Z iCrit)
      {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
      (H:Sys (ball (0:ℂ) 1\⋃i,Z i) (physicalF (ball (0:ℂ) 1) Z) P h)
      {φ θ:Fin q→ℂ→ℂ}(E:∀i,ExteriorPair (Z i) (φ i) (θ i))
      (A:∀i,UniversalEnd (ball (0:ℂ) 1\⋃j,Z j) (𝓝ˢ (Z i)) (θ i) (P (some i)) (h (some i)))
      (hWidths:∀i,(h (some i))⁻¹≤B)
      (hOnto:∀t>0,∃ O∈outerF (ball (0:ℂ) 1),O∩(ball (0:ℂ) 1\⋃i,Z i)⊆P none '' S (min t (h none))),
      let g:ℂ→ℂ:=fun z=>z^d
      let S₀:=ball (0:ℂ) 1\⋃i,Z i
      let D:=ball (0:ℂ) 1\⋃i,Y i
      let U:=g⁻¹'S₀
      let M:=actualPhysicalMiddle (Y:=S₀) P h
      ∀{f:ℂ→ℂ}(hfd:DifferentiableOn ℂ f (ball (0:ℂ) 1))
        (hfm:MapsTo f (ball (0:ℂ) 1) (ball (0:ℂ) 1))
        (hPre:∀i,ball (0:ℂ) 1∩f⁻¹'Z i=Y i)
        {p p':ℂ→ℂ}(hp:Univ S₀ p)(hp':Univ D p')
        {a a':ℂ}(ha:a∈S₀)(ha':a'∈U)(hpa:p 0=a)(hpa':p' 0=a')
        (hg0:g a'=a)(hf0:f a'=a),
        ∃L G:ℂ→ℂ,DifferentiableOn ℂ L (ball 0 1)∧MapsTo L (ball 0 1) U∧L 0=a'∧
          DifferentiableOn ℂ G (ball 0 1)∧MapsTo G (ball 0 1) (ball 0 1)∧G 0=0∧
          (∀z∈ball (0:ℂ) 1,g (L z)=p z)∧(∀z∈ball (0:ℂ) 1,p (G z)=f (L z))∧
          (∀z∈ball (0:ℂ) 1,p z∈M→
            ‖deriv G z‖*(1-‖z‖^2)≤k*(1-‖G z‖^2)):=by
  obtain ⟨R,τ,hR,hR1,hτ,hCollar⟩:=actual_normalized_target_middle_collars (q:=q)
    hB hL0 hr hr1 hδ hL
  obtain ⟨k,hk0,hk1,hCon⟩:=actual_filled_power_middle_contraction hd hq hR hR1 hτ
  refine ⟨k,hk0,hk1,?_⟩
  intro Y Z b hYc hYconn hYn hYb hYD hZc hZconn hZf hZn hZd hZr hDiam next hNext hMap iCrit hCrit
    P h H φ θ E A hWidths hOnto g S₀ D U M f hfd hfm hPre p p' hp hp' a a' ha ha' hpa hpa' hg0 hf0
  obtain ⟨W,C,hC,hWd,hCd,hM⟩:=hCollar Z hZc hZconn hZf hZn hZd hZr hDiam H E A hWidths hOnto
  have hQn:Nontrivial (Fin q):=Fintype.one_lt_card_iff_nontrivial.1 (by simpa using show 1<q by omega)
  obtain ⟨u,v,huv⟩:=hQn.exists_pair_ne
  have hj:∃j:Fin q,next j≠iCrit:=by
    by_cases H:next u=iCrit
    · exact ⟨v,fun h=>huv (hNext (H.trans h.symm))⟩
    · exact ⟨u,H⟩
  obtain ⟨j,hj⟩:=hj
  have hW0:(0:ℂ)∉W (next j):=fun H0=>
    disjoint_left.1 (hWd hj) H0 ((hC iCrit).2.2.1 ((hC iCrit).2.1 hCrit))
  have hS₀:IsOpen S₀:=isOpen_ball.sdiff (isCompact_iUnion hZc).isClosed
  have hD:IsOpen D:=isOpen_ball.sdiff (isCompact_iUnion hYc).isClosed
  have hU:IsOpen U:=hS₀.preimage (continuous_id.pow d)
  have hS0:(0:ℂ)∉S₀:=fun hh=>hh.2 (mem_iUnion.2 ⟨iCrit,hCrit⟩)
  have hUT:U⊆D:=by
    intro x hx
    refine ⟨?_,?_⟩
    · apply mem_ball_zero_iff.2
      by_contra! H
      have HH:=one_le_pow₀ H (n:=d)
      have hN:‖g x‖<1:=mem_ball_zero_iff.1 hx.1
      dsimp[g] at hN
      rw [norm_pow] at hN
      exact (not_lt_of_ge HH) hN
    · intro hy
      obtain ⟨i,hi⟩:=mem_iUnion.1 hy
      exact hx.2 (mem_iUnion.2 ⟨next i,hMap i hi⟩)
  have hfdD:DifferentiableOn ℂ f D:=hfd.mono sdiff_subset
  have hfmD:MapsTo f D S₀:=by
    intro x hx
    refine ⟨hfm hx.1,?_⟩
    intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact hx.2 (mem_iUnion.2 ⟨i,hPre i ▸ (show x∈ball (0:ℂ) 1∩f⁻¹'Z i from ⟨hx.1,hi⟩)⟩)
  have hCov:=actual_power_regular_cover hd hS₀ hS0
  have hReg:∀x∈U,g x∈M→∀{Q:ℂ→ℂ},Univ D Q→Q 0=x→
      lam S₀ (f x)*‖deriv f x‖≤k*‖deriv g x‖*lam S₀ (g x):=by
    intro x hx hxm Q hQ hQ0
    exact hCon Y Z C b hYconn hYn hYb hYD (fun i=>(hC i).2.1)
      (fun i=>(hC i).2.2.2.1) (fun i=>(hC i).2.2.2.2.1)
      (fun i l hil=>hCd hil) (fun i=>(hC i).2.2.2.2.2.1) (fun i=> (hC i).2.2.2.2.2.2)
      next hNext hMap j (hC (next j)).1.isOpen (hC (next j)).1.isBounded
      (actual_Jordan_compl_preconnected (hC (next j)).1) hW0 (hC (next j)).2.2.1
      hS₀ hD hU hCov (f:=f) hfdD hfmD hx (hM _ hxm).1 (hM _ hxm).2 hQ hQ0
  exact actual_filled_inverse_composition hU hD hS₀ hUT hCov (fun _ hx=>hx) hfdD hfmD
    hp hp' ha ha' hpa hpa' hg0 hf0 hk0.le hReg

end GeneralMultibrot.ActualNormalizedFilledEnd
