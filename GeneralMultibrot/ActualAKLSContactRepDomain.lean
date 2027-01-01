/- Actual physical exclusion of every translated contour and
the resulting unique continuous representative in the true
fundamental quotient annulus. -/
module
public import GeneralMultibrot.ActualAKLSContactTranslateSelection
public import GeneralMultibrot.ActualAKLSContactContourLogChain
public import GeneralMultibrot.ActualAKLSPhysicalQuotientRep
public import GeneralMultibrot.ActualAKLSGapBandIncidence
public import GeneralMultibrot.ActualCoLandingPeriod

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSContactQuotientGeometry
open GeneralMultibrot.ActualAKLSPhysicalQuotientRep GeneralMultibrot.ActualAKLSContactContourNesting
open GeneralMultibrot.ActualAKLSContactTranslateSelection
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualAKLSContactRepDomain
set_option maxHeartbeats 4500000

lemma actual_any_unit_circle_time {w:ℂ}(hw:w∈sphere (0:ℂ) 1):
    ∃t:ℝ,w=exp (angularDeck*(t:ℂ)):=by
  obtain ⟨t,ht⟩:=exists_real_angle (mem_sphere_zero_iff_norm.1 hw)
  refine ⟨t,ht.symm.trans ?_⟩
  unfold phaseAngle angularDeck
  congr 1
  push_cast;ring

theorem actual_translated_contour_exclusion {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a u v:ℂ}(ha:a∈multibrotSet d)(hu:‖u‖=1)(hPer:u^(d^n)=u)(hv:0<v.re)
    {r:ℝ}(hr:0<r){χ:ℂ→ℂ}
    (hLin:∀w∈ball (0:ℂ) r,(criticalIter d a)^[n] (χ ((exp v)⁻¹*w))=χ w)
    {L:ℝ→ℂ}(hSL:∀t,L (t+1)=L t+v)
    {T:ℝ}(hRay:∀t≤T,χ (exp (L t))=realRayTime d hd a u n t)
    (F:ℂ≃ₜℂ)(k:ℤ)
    (hF:∀t:ℝ,F (exp (angularDeck*(t:ℂ)))=transverse v^k*quotient v (L t))
    {z l:ℂ}(hz:z∈ball (0:ℂ) r)(hl:exp l=z)
    (hOff:∀s:ℝ,χ z≠realRayTime d hd a u n s):
    ∀m:ℤ,transverse v^m*quotient v l∉contour F:=by
  intro m hm
  obtain ⟨w,hw,he⟩:=hm
  obtain ⟨t,ht⟩:=actual_any_unit_circle_time hw
  rw [ht,hF] at he
  have hA0:transverse v≠0:=exp_ne_zero _
  have hEq:quotient v l=transverse v^(k-m)*quotient v (L t):=by
    apply mul_left_cancel₀ (zpow_ne_zero m hA0)
    rw [←mul_assoc,←zpow_add₀ hA0,show m+(k-m)=k by ring]
    exact he.symm
  obtain ⟨s,hs⟩:=actual_quotient_contour_implies_physical_ray hd hn ha hu hPer hv hr hLin hSL hRay hz hl hEq
  exact hOff s hs

def fundamentalBand (v:ℂ)(F:ℂ≃ₜℂ):Set ℂ:=disk F\scale (transverse v) 1 (closedDisk F)

theorem actual_contact_member_rep_domain {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a u v:ℂ}(ha:a∈multibrotSet d)(hu:‖u‖=1)(hPer:u^(d^n)=u)(hv:0<v.re)
    {r:ℝ}(hr:0<r){χ:ℂ→ℂ}
    (hLin:∀w∈ball (0:ℂ) r,(criticalIter d a)^[n] (χ ((exp v)⁻¹*w))=χ w)
    {L:ℝ→ℂ}(hSL:∀t,L (t+1)=L t+v)
    {T:ℝ}(hRay:∀t≤T,χ (exp (L t))=realRayTime d hd a u n t)
    (F:ℂ≃ₜℂ)(k:ℤ)
    (hF:∀t:ℝ,F (exp (angularDeck*(t:ℂ)))=transverse v^k*quotient v (L t))
    (hF0:(0:ℂ)∈disk F)(hNest:scale (transverse v) 1 (closedDisk F)⊆disk F)
    {z:ℂ}(hz:z∈ball (0:ℂ) r)(hz0:z≠0)
    (hOff:∀s:ℝ,χ z≠realRayTime d hd a u n s):
    z∈repDomain v (fundamentalBand v F):=by
  have hA:=transverse_norm_lt_one hv
  have hA0:transverse v≠0:=norm_pos_iff.1 hA.1
  have hCont:=actual_translated_contour_exclusion hd hn ha hu hPer hv hr hLin hSL hRay F k hF
    hz (exp_log hz0) hOff
  have hFo:IsOpen (disk F):=F.isOpenMap _ isOpen_ball
  have hFb:Bornology.IsBounded (disk F):=((isCompact_closedBall (0:ℂ) 1).image F.continuous).isBounded.subset
    (image_mono ball_subset_closedBall)
  have hUnique:=actual_unique_point_fundamental_translate hA0 hA.2 hFo hFb hF0
    (by rw [closure_disk];exact hNest) (w:=quotient v (log z)) (exp_ne_zero _)
    (fun m=>by rw [frontier_disk];exact hCont m)
  rw [closure_disk] at hUnique
  exact actual_rep_domain_of_unique_translates (exp_log hz0) rfl hUnique

theorem actual_contact_representative_avoids_contour {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a u v:ℂ}(ha:a∈multibrotSet d)(hu:‖u‖=1)(hPer:u^(d^n)=u)(hv:0<v.re)
    {r:ℝ}(hr:0<r){χ:ℂ→ℂ}
    (hLin:∀w∈ball (0:ℂ) r,(criticalIter d a)^[n] (χ ((exp v)⁻¹*w))=χ w)
    {L:ℝ→ℂ}(hSL:∀t,L (t+1)=L t+v)
    {T:ℝ}(hRay:∀t≤T,χ (exp (L t))=realRayTime d hd a u n t)
    (G:ℂ≃ₜℂ)(k:ℤ)
    (hG:∀t:ℝ,G (exp (angularDeck*(t:ℂ)))=transverse v^k*quotient v (L t))
    {A:Set ℂ}{z:ℂ}(hz:z∈ball (0:ℂ) r)
    (hRep:z∈repDomain v A)
    (hOff:∀s:ℝ,χ z≠realRayTime d hd a u n s):
    representative v A z∉contour G:=by
  obtain ⟨_,l,hl,hq⟩:=representative_has hRep
  have he:=actual_translated_contour_exclusion hd hn ha hu hPer hv hr hLin hSL hRay G k hG hz hl hOff (0:ℤ)
  rw [zpow_zero,one_mul,hq] at he
  exact he

end GeneralMultibrot.ActualAKLSContactRepDomain
