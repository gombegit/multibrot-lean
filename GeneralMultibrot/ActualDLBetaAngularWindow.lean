/-
Exact zero-angle inverse branch for the marked old β. Every lift
is at the actual physical landing and is normalized by the marked
fixed ray 0. This supplies the genuine angular shrink of the
behind-window (without a binary extreme pairing).
-/
module
public import GeneralMultibrot.ActualDLSectorPullbacks
public import GeneralMultibrot.ActualFixedSectorComplements
public import GeneralMultibrot.ActualInverseSectorExact
public import GeneralMultibrot.ActualNestedRawStripMarks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLSectorPullbacks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualInverseSectorExact GeneralMultibrot.ActualNestedRawStripMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualDLBetaAngularWindow
set_option maxHeartbeats 1500000

/-- A genuine ray at a distinct point which meets a ray-pair sector
cannot leave that sector, including its landing. -/
theorem actual_distinct_ray_whole_in_sector {d:ℕ}(hd:2≤d){c x y:ℂ}(hc:c∈multibrotSet d)
    (hxy:x≠y){A B θ:ℝ}(hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)
    (hθ:θ∈landingAngles d hd c y)
    (hMeet:(actualClosedRay hd c θ y∩inside hd c x A B).Nonempty):
    actualClosedRay hd c θ y⊆inside hd c x A B:=by
  have hR:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hθ
  have hC:IsPreconnected (actualClosedRay hd c θ y):=isPreconnected_Ici.image _ (completedRay_continuous hd hc hR).continuousOn
  have hSub:actualClosedRay hd c θ y⊆(cut hd c x A B)ᶜ:=by
    intro v hv hv'
    exact disjoint_left.1 (star_disjoint hd hc hxy) (union_subset (ray_sub_star hd hA) (ray_sub_star hd hB) hv') (ray_sub_star hd hθ hv)
  obtain ⟨z,hz,hzI⟩:=hMeet
  have he:inside hd c x A B=connectedComponentIn (cut hd c x A B)ᶜ z:=connectedComponentIn_eq hzI
  rw[he]
  exact hC.subset_connectedComponentIn hz hSub

/-- Calibrated unramified pullback of an actual c-free ray sector
whose angular lift contains 0, under the branch fixed at β. -/
theorem actual_zero_normalized_inverse_sector {d:ℕ}(hd:2≤d){c a b:ℂ}
    (hc:c∈multibrotSet d)(hb:criticalIter d c b=b)(hab:a≠b)(hac:a≠c)
    (hb0:(0:ℝ)∈landingAngles d hd c b)
    {A B:ℝ}(hA0:A<0)(hB0:0<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hbS:b∈inside hd c a A B)(hcS:c∉inside hd c a A B):
    ∃x:ℂ,criticalIter d c x=a∧x≠b∧
      A/(d:ℝ)∈landingAngles d hd c x∧B/(d:ℝ)∈landingAngles d hd c x∧
      b∈inside hd c x (A/d) (B/d)∧
      BijOn (criticalIter d c) (inside hd c x (A/d) (B/d)) (inside hd c a A B):=by
  let f:=criticalIter d c
  have hAB:A<B:=hA0.trans hB0
  obtain ⟨x,k,hx,hL,hR,hxB,hBij⟩:=actual_sector_pullback_at_point hd hc hAB hB1 hA hB hac hcS
    (show f b∈inside hd c a A B from by change criticalIter d c b∈_;rw[hb];exact hbS)
  have hxb:x≠b:=by intro he;rw[he,hb] at hx;exact hab hx.symm
  let P:ℝ:=(A+(k:ℝ))/d
  let Q:ℝ:=(B+(k:ℝ))/d
  let U:=inside hd c x P Q
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hPQ:P<Q:=(div_lt_div_iff_of_pos_right hdR).2 (by linarith)
  have hQ1:Q<P+1:=by
    have he:Q-P=(B-A)/(d:ℝ):=by dsimp[P,Q];ring
    have hd2:(2:ℝ)≤d:=by exact_mod_cast hd
    have hh:(B-A)/(d:ℝ)<1:=(div_lt_one hdR).2 (by linarith)
    linarith
  have hR0:actualClosedRay hd c 0 b⊆U:=actual_distinct_ray_whole_in_sector hd hc hxb hL hR hb0
    ⟨b,⟨0,le_rfl,by simp[completedRay,extendLanding]⟩,hxB⟩
  have hZ:physicalStrip hd c (1,0)∈U:=hR0 ⟨1,by norm_num,by simp[completedRay,extendLanding]⟩
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hL
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hR
  obtain ⟨⟨s,θ⟩,⟨hs,hθ⟩,he⟩:=(exterior_mem_sector_iff hd hc hPQ hQ1 hPL hQL
    (show 0<greenPotential d c (physicalStrip hd c (1,0)) by rw[physicalStrip_green hd hc one_pos];norm_num)).1 hZ
  obtain ⟨l,hl⟩:=((physicalStrip_fibers hd hc one_pos hs).1 he.symm).2
  have hθl:θ=(l:ℝ):=by simpa using hl
  have hBounds:A<(d:ℝ)*l-k∧(d:ℝ)*l-k<B:=by
    rw[hθl] at hθ
    dsimp[P,Q] at hθ
    constructor
    · have h: A+(k:ℝ) < (l:ℝ)*d:=(div_lt_iff₀ hdR).1 hθ.1
      linarith
    · have h:(l:ℝ)*d<B+(k:ℝ):=(lt_div_iff₀ hdR).1 hθ.2
      linarith
  have hLow:(-1:ℤ)<(d:ℤ)*l-k:=by
    exact_mod_cast (show (-1:ℝ)<(d:ℝ)*l-k by linarith[hBounds.1])
  have hHigh:(d:ℤ)*l-k<1:=by
    exact_mod_cast (show (d:ℝ)*l-k<1 by linarith[hBounds.2])
  have hInt:(d:ℤ)*l-k=0:=by omega
  have hK:k=(d:ℤ)*l:=by omega
  have hKr:(k:ℝ)=(d:ℝ)*l:=by exact_mod_cast hK
  have hPe:P=A/d+(l:ℝ):=by dsimp[P];rw[hKr];field_simp <;> ring
  have hQe:Q=B/d+(l:ℝ):=by dsimp[Q];rw[hKr];field_simp <;> ring
  have hLdA:A/d∈landingAngles d hd c x:=by
    have h:=landingAngles_add_int hL (-l)
    rw[show (P:ℝ)+(((-l):ℤ):ℝ)=A/d by rw[hPe];push_cast;ring] at h
    exact h
  have hLdB:B/d∈landingAngles d hd c x:=by
    have h:=landingAngles_add_int hR (-l)
    rw[show (Q:ℝ)+(((-l):ℤ):ℝ)=B/d by rw[hQe];push_cast;ring] at h
    exact h
  have hEq:U=inside hd c x (A/d) (B/d):=by
    change gapSector hd c x P Q=gapSector hd c x (A/d) (B/d)
    rw[hPe,hQe,gapSector_int_shift]
  exact ⟨x,hx,hxb,hLdA,hLdB,hEq ▸ hxB,hEq ▸ hBij⟩

end GeneralMultibrot.ActualDLBetaAngularWindow
