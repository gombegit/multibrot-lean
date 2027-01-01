/-
Actual DL W4 sectors in any degree: every preimage through a
critical-value-free ray-pair sector is the whole genuine lifted
sector of its two appropriately lifted ray phases. The angle
arithmetic uses d^m, not two selected branches.
Adapted from Kurik MLC/WvA and WvB (pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0),
using already verified actual arbitrary-degree inverse-sector charts.
-/
module
public import GeneralMultibrot.ActualInverseSectorExact
public import GeneralMultibrot.ActualCFreeGapPullback
public import GeneralMultibrot.ActualOldAttachmentTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualSectorSimplyConnected GeneralMultibrot.ActualInverseSectorExact
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.PrimitiveMarkedContacts GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.BoundedLocalBranches
namespace GeneralMultibrot.ActualDLSectorPullbacks
set_option maxHeartbeats 2200000

/-- In the presence of a genuine point in the preimage, calibrate
the physical inverse branch at that very point (not an arbitrary
preimage vertex). All d sheets are allowed. -/
theorem actual_sector_pullback_at_point {d:ℕ}(hd:2≤d){c y z:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hyc:y≠c)(hcS:c∉inside hd c y A B)
    (hz:criticalIter d c z∈inside hd c y A B):
    ∃x:ℂ,∃k:ℤ,criticalIter d c x=y∧
      (A+(k:ℝ))/d∈landingAngles d hd c x∧(B+(k:ℝ))/d∈landingAngles d hd c x∧
      z∈inside hd c x ((A+(k:ℝ))/d) ((B+(k:ℝ))/d)∧
      BijOn (criticalIter d c) (inside hd c x ((A+(k:ℝ))/d) ((B+(k:ℝ))/d)) (inside hd c y A B):=by
  let S:=inside hd c y A B
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨hSo,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hRef:physicalStrip hd c (1,(A+B)/2)∈S:=hLeft
    ⟨(1,(A+B)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hSC:IsSimplyConnected S:=actual_ray_pair_sector_simplyConnected hd hc hAL hBL
    (connectedComponentIn_subset _ _ hRef)
  obtain ⟨L,Ld,Lexp⟩:=holomorphic_log hSo hSC
    ((differentiable_id.sub_const c).differentiableOn:DifferentiableOn ℂ (fun w=>w-c) S)
    (fun w hw he=>hcS (sub_eq_zero.1 he ▸ hw))
  let Q:ℂ→ℂ:=fun w=>exp (L w/(d:ℂ))
  have hdC:(d:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
  have hQ(w:ℂ)(hw:w∈S):Q w^d=w-c:=by
    dsimp[Q];rw[←exp_nat_mul,show (d:ℂ)*(L w/(d:ℂ))=L w by field_simp,Lexp w hw]
    rfl
  let ζ:=z/Q (criticalIter d c z)
  have hP:ζ^d=1:=by
    have hne:criticalIter d c z-c≠0:=sub_ne_zero.2 (by
      intro he
      have hzS:criticalIter d c z∈S:=hz
      exact hcS (show c∈S from he ▸ hzS))
    dsimp[ζ];rw[div_pow,hQ _ hz,show z^d=criticalIter d c z-c by simp[criticalIter],div_self hne]
  let g:ℂ→ℂ:=fun w=>ζ*Q w
  have hg:ContinuousOn g S:=((Ld.div_const _).cexp.const_mul ζ).continuousOn
  have hgInv:∀w∈S,criticalIter d c (g w)=w:=by
    intro w hw
    change (ζ*Q w)^d+c=w
    rw[mul_pow,hP,one_mul,hQ _ hw,sub_add_cancel]
  have hAt:g (criticalIter d c z)=z:=by
    dsimp[g,ζ];exact div_mul_cancel₀ _ (exp_ne_zero _)
  obtain ⟨x,k,hx,hα,hβ,hU,hBij⟩:=actual_inverse_sector_of_branch hd hc hAB hB1 hA hB hyc
    (g:=g) hcS hg hgInv
  refine ⟨x,k,hx,hα,hβ,?_,hBij⟩
  unfold inside cut
  rw[hU]
  exact ⟨criticalIter d c z,hz,hAt⟩

/-- Pulling any actual sector whose entire boundary and interior are
missed by the critical-value orbit through any m-fold iterate
produces genuine angular inverse sectors at all actual preimages. -/
theorem actual_sector_iterated_pullback_at_point {d:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hCrit:∀m:ℕ,(criticalIter d c)^[m] c∉inside hd c y A B)
    (hReg:∀m:ℕ,(criticalIter d c)^[m] c≠y):
    ∀m:ℕ,∀z:ℂ,(criticalIter d c)^[m] z∈inside hd c y A B→
    ∃x:ℂ,∃k:ℤ,(criticalIter d c)^[m] x=y∧
      (A+(k:ℝ))/(d:ℝ)^m∈landingAngles d hd c x∧
      (B+(k:ℝ))/(d:ℝ)^m∈landingAngles d hd c x∧
      z∈inside hd c x ((A+(k:ℝ))/(d:ℝ)^m) ((B+(k:ℝ))/(d:ℝ)^m)∧
      BijOn ((criticalIter d c)^[m])
        (inside hd c x ((A+(k:ℝ))/(d:ℝ)^m) ((B+(k:ℝ))/(d:ℝ)^m))
        (inside hd c y A B):=by
  let f:=criticalIter d c
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  intro m
  induction m with
  | zero =>
    intro z hz
    refine ⟨y,0,rfl,?_,?_,?_,?_⟩ <;> simp_all
    exact bijOn_id _
  | succ m ih =>
    intro z hz
    rw[iterate_succ_apply] at hz
    obtain ⟨x,k,hx,hα,hβ,hAt,hBij⟩:=ih (f z) hz
    let α:ℝ:=(A+(k:ℝ))/(d:ℝ)^m
    let β:ℝ:=(B+(k:ℝ))/(d:ℝ)^m
    have ht:α<β:=(div_lt_div_iff_of_pos_right (pow_pos hdR _)).2 (by linarith)
    have hSmall:β<α+1:=by
      have hh:(β-α)=(B-A)/(d:ℝ)^m:=by dsimp[α,β];ring
      rw[show β=α+(β-α) by ring,hh]
      have hb: B-A<(d:ℝ)^m:=lt_of_lt_of_le (by linarith) (one_le_pow₀ hd1)
      linarith [(div_lt_one (pow_pos hdR m)).2 hb]
    have hCy:x≠c:=fun he=>hReg m (he ▸ hx)
    have hCnot:c∉inside hd c x α β:=fun h=>hCrit m (hBij.mapsTo h)
    obtain ⟨v,j,hv,hα',hβ',hz',hBij'⟩:=actual_sector_pullback_at_point hd hc ht hSmall hα hβ hCy hCnot hAt
    let J:ℤ:=k+(d:ℤ)^m*j
    have he(u:ℝ):((u+(k:ℝ))/(d:ℝ)^m+(j:ℝ))/d=(u+(J:ℝ))/(d:ℝ)^(m+1):=by
      dsimp[J];push_cast;rw[pow_succ];field_simp;ring
    change (α+(j:ℝ))/d∈landingAngles d hd c v at hα'
    change (β+(j:ℝ))/d∈landingAngles d hd c v at hβ'
    change z∈inside hd c v ((α+(j:ℝ))/d) ((β+(j:ℝ))/d) at hz'
    change BijOn f (inside hd c v ((α+(j:ℝ))/d) ((β+(j:ℝ))/d)) (inside hd c x α β) at hBij'
    dsimp[α,β] at hα' hβ' hz' hBij'
    rw[he A] at hα'
    rw[he B] at hβ'
    rw[he A,he B] at hz' hBij'
    refine ⟨v,J,by rw[iterate_succ_apply,hv,hx],hα',hβ',hz',?_⟩
    rw[iterate_succ]
    exact hBij.comp hBij'

end GeneralMultibrot.ActualDLSectorPullbacks
