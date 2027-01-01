/- Integrated actual finite narrow-copy physical geometry. The independent draft source hashes are preserved in drafts-narrow-physical; no circular tuning/copy connectedness assumption. -/
module
public import GeneralMultibrot.ActualNarrowFixedStrips
public import GeneralMultibrot.ActualNarrowGateCore
public import GeneralMultibrot.ActualRawBoundaryPairs
public import GeneralMultibrot.ActualNarrowSampleComponent
public import GeneralMultibrot.ActualShortestPortraitSector
public import GeneralMultibrot.ActualNarrowGapPreperiod
public import GeneralMultibrot.StrictPreperiodicParabolicExclusion
public import GeneralMultibrot.PostcriticalPhaseCorrespondence
public import GeneralMultibrot.ActualSatelliteClosedLimb
public import GeneralMultibrot.PeriodicLandingMonodromy
public import GeneralMultibrot.ActualNarrowCopyLocus
public import GeneralMultibrot.ActualLandingPhasePeriod
public import GeneralMultibrot.RayPullbackLanding
public import GeneralMultibrot.ActualRayStripPullback
public import GeneralMultibrot.ActualMarkedPreimageIsolation
public import GeneralMultibrot.ActualOrbitPortraitUnlink
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualShiftedRayModel GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualSectorJordanApproach
section PartActualNarrowAllowedDigits
/- Literal affine digits of the true narrow puzzle exterior. The
allowed integer labels come from an actual source component, and
every positive sample is equivalent to this same finite union. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowFixedStrips
open GeneralMultibrot.ActualNarrowCoreTransport GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowSampleComponent GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualSectorSample GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNarrowAllowedDigits
set_option maxHeartbeats 2400000

variable {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}

def digitSample {d:ℕ}(hd:2 ≤ d)(c:ℂ)(n:ℕ)(A B:ℝ)(j:ℤ):ℂ:=
  physicalStrip hd c (1/(2*(d:ℝ)^n),((A+B)/2+j)/(d:ℝ)^n)

def allowedDigits {d:ℕ}(hd:2 ≤ d)(c:ℂ)(n:ℕ)(A B:ℝ)(jA jB:ℤ):Set ℤ:=
  {j ∈ Icc jA jB|digitSample hd c n A B j ∈ narrowPuzzle hd c n A B}

lemma allowedDigits_finite (jA jB:ℤ): (allowedDigits hd c n A B jA jB).Finite:=
  (finite_Icc jA jB).subset (fun _ h =>h.1)

lemma physical_digit_return (G:Gate (n:=n) hd c q A B 1 P V)
    {s v:ℝ}(hs:0<s)(j:ℤ):
    (criticalIter d c)^[n] (physicalStrip hd c (s/(d:ℝ)^n,(v+j)/(d:ℝ)^n))=
      physicalStrip hd c (s,v):=by
  have hD:0<(d:ℝ)^n:=by positivity
  rw [physicalStrip_iterate hd G.hc (q:=(s/(d:ℝ)^n,(v+j)/(d:ℝ)^n)) (div_pos hs hD) n]
  change physicalStrip hd c ((d:ℝ)^n*(s/(d:ℝ)^n),(d:ℝ)^n*((v+j)/(d:ℝ)^n))=_
  have h₁:(d:ℝ)^n*(s/(d:ℝ)^n)=s:=by field_simp
  have h₂:(d:ℝ)^n*((v+(j:ℝ))/(d:ℝ)^n)=v+j:=by field_simp
  rw [h₁,h₂,physical_turn]

/-- The literal affine strip, at any positive interior height and
target angle, belongs to the narrow puzzle iff its fixed sample does. -/
theorem digit_strip_const (G:Gate (n:=n) hd c q A B 1 P V)
    (j:ℤ){s v:ℝ}(hs:s ∈ Ioo 0 1)(hv:v ∈ Ioo A B):
    physicalStrip hd c (s/(d:ℝ)^n,(v+j)/(d:ℝ)^n) ∈ narrowPuzzle hd c n A B↔
      digitSample hd c n A B j ∈ narrowPuzzle hd c n A B:=by
  let D:ℝ:=(d:ℝ)^n
  let E:=Ioo (0:ℝ) 1×ˢ Ioo A B
  let e:ℝ × ℝ→ℂ:=fun p =>physicalStrip hd c (p.1/D,(p.2+j)/D)
  let R:=sectorBelow hd c A B 1 q
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let W:=narrowPuzzle hd c n A B
  have hW:W=connectedComponentIn (F⁻¹' R) (narrowSample hd c n A B):=actual_narrow_puzzle_eq_raw_component hd G.hc G.hAB G.hB1 G.hA G.hB G.hAP
  have hEc:IsPreconnected (e '' E):= (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd G.hc).comp
      (show Continuous (fun p:ℝ × ℝ =>(p.1/D,(p.2+j)/D)) by fun_prop).continuousOn (fun p hp =>by change 0<p.1/D;positivity [hp.1.1]))
  obtain ⟨_,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  have hER:e '' E⊆F⁻¹' R:=by
    rintro _ ⟨p,hp,rfl⟩
    change (criticalIter d c)^[n] (physicalStrip hd c (p.1/D,(p.2+j)/D)) ∈ R
    rw [physical_digit_return G hp.1.1]
    refine ⟨hLeft ⟨p,⟨hp.1.1,hp.2⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c p)<1
    rw [physicalStrip_green hd G.hc hp.1.1];exact hp.1.2
  have hx:e (s,v) ∈ e '' E:=⟨_,⟨hs,hv⟩,rfl⟩
  have hy:digitSample hd c n A B j ∈ e '' E:=by
    refine ⟨(1/2,(A+B)/2),⟨⟨by norm_num,by norm_num⟩,⟨by linarith [G.hAB],by linarith [G.hAB]⟩⟩,?_⟩
    dsimp [e,digitSample,D];congr 1 <;> field_simp
  change e (s,v) ∈ W↔_
  constructor
  · intro h
    have he:=hEc.subset_connectedComponentIn hx hER hy
    change e (s,v) ∈ W at h
    change digitSample hd c n A B j ∈ W
    rw [hW] at h ⊢
    rwa [connectedComponentIn_eq h]
  · intro h
    have he:=hEc.subset_connectedComponentIn hy hER hx
    change digitSample hd c n A B j ∈ W at h
    change e (s,v) ∈ W
    rw [hW] at h ⊢
    rwa [connectedComponentIn_eq h]

/-- These literal labels are physically identical for any two
parameters with the same old characteristic pair. -/
theorem allowed_digits_same {c' q':ℂ}{P' V':Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V)(G':Gate (n:=n) hd c' q' A B 1 P' V')(jA jB:ℤ):
    allowedDigits hd c n A B jA jB=allowedDigits hd c' n A B jA jB:=by
  ext j
  change (j ∈ Icc jA jB∧digitSample hd c n A B j ∈ narrowPuzzle hd c n A B)↔
    (j ∈ Icc jA jB∧digitSample hd c' n A B j ∈ narrowPuzzle hd c' n A B)
  rw [Gate.narrowPuzzle_eq G,Gate.narrowPuzzle_eq G']
  unfold digitSample
  have hS:0<1/(2*(d:ℝ)^n):=by positivity
  exact and_congr_right (fun _=>by simpa only [Nat.sub_zero] using
    (Iff.intro (core_strip_transport G G' G.hn hS) (core_strip_transport G' G G'.hn hS)))

/-- All actual angular possibilities of a narrow puzzle on the old
inner angular interval are precisely the finite affine strips of
these labels. -/
theorem actual_narrow_strip_membership (G:Gate (n:=n) hd c q A B 1 P V)
    {jA jB:ℤ}(hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    {s θ:ℝ}(hs:s ∈ Ioo 0 (1/(d:ℝ)^n))(hθ:θ ∈ Ioo A B):
    physicalStrip hd c (s,θ) ∈ narrowPuzzle hd c n A B↔
      ∃j ∈ allowedDigits hd c n A B jA jB,
        θ ∈ Ioo ((A+j)/(d:ℝ)^n) ((B+j)/(d:ℝ)^n):=by
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D:=by positivity
  have hs':D*s ∈ Ioo 0 1:=⟨mul_pos hD hs.1,by simpa [mul_comm] using (lt_div_iff₀ hD).1 hs.2⟩
  obtain ⟨_,_,hDis,_,hLeft,hRight⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  constructor
  · intro hz
    have hF:(criticalIter d c)^[n] (physicalStrip hd c (s,θ)) ∈ sectorBelow hd c A B 1 q:=by
      rw [Gate.narrowPuzzle_eq G] at hz;exact hz.2
    rw [physicalStrip_iterate hd G.hc hs.1 n] at hF
    change physicalStrip hd c (D*s,D*θ) ∈ sectorBelow hd c A B 1 q at hF
    have hGF:0<greenPotential d c (physicalStrip hd c (D*s,D*θ)):=by
      rw [physicalStrip_green hd G.hc hs'.1];exact hs'.1
    have hCut:physicalStrip hd c (D*s,D*θ)∉actualClosedRay hd c A q∪actualClosedRay hd c B q:=connectedComponentIn_subset _ _ hF.1
    have hExt:physicalStrip hd c (D*s,D*θ) ∈ exteriorSector hd c A B:=by
      rcases exterior_point_on_one_side hd G.hc G.hAB G.hB1 G.landingA G.landingB hGF hCut with h|h
      · exact h
      · exact (disjoint_left.1 hDis hF.1 (hRight h)).elim
    obtain ⟨p,hp,he⟩:=hExt
    obtain ⟨hEq,j,hj⟩:=(physicalStrip_fibers hd G.hc hp.1 hs'.1).1 he
    change D*θ=p.2+j at hj
    have hjA':(jA:ℝ)-1<j:=by
      change D*A=A+jA at hjA
      linarith [mul_lt_mul_of_pos_left hθ.1 hD,hp.2.2,G.hB1]
    have hjB':(j:ℝ)<jB+1:=by
      change D*B=B+jB at hjB
      linarith [mul_lt_mul_of_pos_left hθ.2 hD,hp.2.1,G.hB1]
    have hBounds:j ∈ Icc jA jB:=by
      have hL:(jA-1:ℤ)<j:=by exact_mod_cast hjA'
      have hR:j<jB+1:=by exact_mod_cast hjB'
      exact ⟨by omega,by omega⟩
    have hS':D*s/D=s:=by field_simp
    have hθ':(p.2+(j:ℝ))/D=θ:=(div_eq_iff hD.ne').2 (by linarith)
    have hz':physicalStrip hd c (D*s/D,(p.2+j)/D) ∈ narrowPuzzle hd c n A B:=by rw [hS',hθ'];exact hz
    have hsel:digitSample hd c n A B j ∈ narrowPuzzle hd c n A B:=(digit_strip_const G j hs' hp.2).1 hz'
    refine ⟨j,⟨hBounds,hsel⟩,?_⟩
    constructor
    · apply (div_lt_iff₀ hD).2;linarith [hp.2.1]
    · apply (lt_div_iff₀ hD).2;linarith [hp.2.2]
  · rintro ⟨j,hj,hAng⟩
    let v:=D*θ-j
    have hv:v ∈ Ioo A B:=by
      exact ⟨by dsimp [v];linarith [(div_lt_iff₀ hD).1 hAng.1],by dsimp [v];linarith [(lt_div_iff₀ hD).1 hAng.2]⟩
    have he₁:D*s/D=s:=by field_simp
    have he₂:(v+(j:ℝ))/D=θ:=by dsimp [v];field_simp;ring
    have h:physicalStrip hd c (D*s/D,(v+j)/D) ∈ narrowPuzzle hd c n A B:=(digit_strip_const G j hs' hv).2 hj.2
    rwa [he₁,he₂] at h

/-- Distinct selected integer strips have distinct last base-d
digits, as a consequence of actual univalence of the n−1 tail. -/
theorem actual_allowed_last_digit_inj (G:Gate (n:=n) hd c q A B 1 P V)
    {jA jB i j:ℤ}(hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (hi:i ∈ allowedDigits hd c n A B jA jB)(hj:j ∈ allowedDigits hd c n A B jA jB)
    (hCong:(d:ℤ)∣j-i):i=j:=by
  let D:ℝ:=(d:ℝ)^n
  let M:ℝ:=(A+B)/2
  have hD:0<D:=by positivity
  have hD1:1 ≤ D:=one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hd0:0<(d:ℝ):=by positivity
  have ht:0<1/(2*D):=by positivity
  have hiW:digitSample hd c n A B i ∈ backwardSource d c n 0 V q:=by
    have h:=hi.2;rw [Gate.narrowPuzzle_eq G] at h;exact h.1
  have hjW:digitSample hd c n A B j ∈ backwardSource d c n 0 V q:=by
    have h:=hj.2;rw [Gate.narrowPuzzle_eq G] at h;exact h.1
  obtain ⟨k,hk⟩:=hCong
  have hPow:(d:ℝ)^(n-1)*(d:ℝ)=D:=by
    have hn:=G.hn
    rw [←pow_succ,show n-1+1=n by omega]
  have hMapEq:(criticalIter d c)^[n-1] (digitSample hd c n A B i)=
      (criticalIter d c)^[n-1] (digitSample hd c n A B j):=by
    unfold digitSample
    rw [physicalStrip_iterate hd G.hc ht (n-1),physicalStrip_iterate hd G.hc ht (n-1)]
    apply (physicalStrip_fibers hd G.hc (q:=((d:ℝ)^(n-1)*(1/(2*D)),(d:ℝ)^(n-1)*((M+i)/D)))
      (q':=((d:ℝ)^(n-1)*(1/(2*D)),(d:ℝ)^(n-1)*((M+j)/D))) (by dsimp;positivity) (by dsimp;positivity)).2
    refine ⟨rfl,⟨k,?_⟩⟩
    change (d:ℝ)^(n-1)*((M+(j:ℝ))/D)=(d:ℝ)^(n-1)*((M+(i:ℝ))/D)+k
    have hkR:(j:ℝ)-(i:ℝ)=(d:ℝ)*(k:ℝ):=by exact_mod_cast hk
    have hScale(x:ℝ):(d:ℝ)^(n-1)*(x/D)=x/(d:ℝ):=by
      rw [←hPow]
      field_simp
    rw [hScale,hScale]
    apply (div_eq_iff hd0.ne').2
    field_simp
    nlinarith
  have hEq:=G.hTail hiW hjW hMapEq
  obtain ⟨_,l,hl⟩:=(physicalStrip_fibers hd G.hc (q:=(1/(2*D),(M+i)/D)) (q':=(1/(2*D),(M+j)/D)) ht ht).1 hEq
  change (M+(j:ℝ))/D=(M+(i:ℝ))/D+l at hl
  have hJR:(j:ℝ)-(i:ℝ)=(l:ℝ)*D:=by field_simp at hl;nlinarith
  have hiA:(jA:ℝ) ≤ i:=by exact_mod_cast hi.1.1
  have hiB:(i:ℝ) ≤ jB:=by exact_mod_cast hi.1.2
  have hjA':(jA:ℝ) ≤ j:=by exact_mod_cast hj.1.1
  have hjB':(j:ℝ) ≤ jB:=by exact_mod_cast hj.1.2
  have hRange:(jB:ℝ)-(jA:ℝ)<D:=by
    change D*A=A+jA at hjA
    change D*B=B+jB at hjB
    nlinarith [mul_le_mul_of_nonneg_left (show B-A ≤ 1 by linarith [G.hB1]) (sub_nonneg.mpr hD1)]
  have hL:(-1:ℝ)<l:=by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h hD.le]
  have hR:(l:ℝ)<1:=by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h hD.le]
  have hl0:l=0:=by
    have h₁:(-1:ℤ)<l:=by exact_mod_cast hL
    have h₂:l<1:=by exact_mod_cast hR
    omega
  rw [hl0,Int.cast_zero,zero_mul,sub_eq_zero] at hJR
  exact_mod_cast hJR.symm

end GeneralMultibrot.ActualNarrowAllowedDigits
end PartActualNarrowAllowedDigits

section PartActualNarrowExtremeDigits
/- Both extreme affine digits of the actual narrow puzzle are
selected, from the actual two old boundary rays. This ensures that
new interior gaps at every level use a nonextreme final digit. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowAllowedDigits
open GeneralMultibrot.ActualNarrowFixedStrips GeneralMultibrot.ActualSectorSample
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualBackwardSectorChain
namespace GeneralMultibrot.ActualNarrowExtremeDigits
set_option maxHeartbeats 1800000

/-- Actual arbitrary small left angular perturbation into an open
neighborhood of a landed ray, without any angular reflection model. -/
theorem actual_left_ray_sample {d:ℕ}(hd:2 ≤ d){c p:ℂ}(hc:c ∈ multibrotSet d)
    {α H E:ℝ}(hH:0<H)(hE:0<E)
    (hland:Tendsto (fun u =>physicalStrip hd c (u,α)) (𝓝[>]0) (𝓝 p))
    {W:Set ℂ}(hWo:IsOpen W)(hpW:p ∈ W):
    ∃t ∈ Ioo 0 H,∃e ∈ Ioo 0 E,physicalStrip hd c (t,α-e) ∈ W:=by
  have hnear:=hland.eventually (hWo.mem_nhds hpW)
  have hsmall:∀ᶠ v:ℝ in 𝓝[>]0,v ∈ Ioo (0:ℝ) H:=Ioo_mem_nhdsGT hH
  obtain ⟨t,ht,htW⟩:=(hsmall.and hnear).exists
  have hcurve:Continuous (fun e:ℝ =>physicalStrip hd c (t,α-e)):=by
    apply ContinuousOn.comp_continuous (continuousOn_physicalStrip hd hc)
      (continuous_const.prodMk (continuous_const.sub continuous_id))
    intro e;exact ht.1
  obtain ⟨δ,hδ,hδsub⟩:=Metric.mem_nhds_iff.mp
    (hcurve.continuousAt (show W ∈ 𝓝 (physicalStrip hd c (t,α-0)) by simpa using hWo.mem_nhds htW))
  let e:=min E δ/2
  have he:0<e:=half_pos (lt_min hE hδ)
  have heE:e<E:=(half_lt_self (lt_min hE hδ)).trans_le (min_le_left _ _)
  have heδ:e<δ:=(half_lt_self (lt_min hE hδ)).trans_le (min_le_right _ _)
  exact ⟨t,ht,e,⟨he,heE⟩,hδsub (by simpa [Real.dist_eq,abs_of_pos he] using heδ)⟩

theorem actual_extreme_digits_selected {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){jA jB:ℤ}
    (hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB):
    jA<jB∧jA ∈ allowedDigits hd c n A B jA jB∧jB ∈ allowedDigits hd c n A B jA jB:=by
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D:=by positivity
  have hDgt:1<D:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) G.hn.ne'
  have hjAB:jA<jB:=by
    have h: (jA:ℝ)<jB:=by
      change D*A=A+jA at hjA
      change D*B=B+jB at hjB
      nlinarith [mul_pos (sub_pos.mpr hDgt) (sub_pos.mpr G.hAB)]
    exact_mod_cast h
  have ht:1/(2*D) ∈ Ioo 0 (1/D):=⟨by positivity,by rw [div_lt_div_iff₀ (by positivity) hD];nlinarith⟩
  have hAng:A<(A+B)/2:=by linarith [G.hAB]
  have hAngB:(A+B)/2<B:=by linarith [G.hAB]
  have hL:digitSample hd c n A B jA ∈ narrowPuzzle hd c n A B:=by
    rw [Gate.narrowPuzzle_eq G]
    have hS:((A+B)/2+(jA:ℝ))/D=A+(B-A)/(2*D):=by
      apply (div_eq_iff hD.ne').2
      change D*A=A+jA at hjA
      field_simp
      nlinarith
    unfold digitSample
    rw [show (d:ℝ)^n=D from rfl,hS]
    have h:=Gate.canonical_left_strip G
    apply h
    refine ⟨(1/(2*D),A+(B-A)/(2*D)),⟨ht,?_⟩,rfl⟩
    have hPos:0<(B-A)/D:=div_pos (sub_pos.mpr G.hAB) hD
    rw [show (B-A)/(2*D)=(B-A)/D/2 by field_simp]
    constructor <;> linarith
  let U:=backwardSource d c n 0 V q
  obtain ⟨s,hs,e,he,hz⟩:=actual_left_ray_sample hd G.hc (one_div_pos.mpr hD) (div_pos (sub_pos.mpr G.hAB) hD)
    G.landingB (G.phase_open 0) (show q ∈ U by simpa only [orbitPoint,iterate_zero,id_eq] using G.phase_mark (k:=0) (by omega))
  let v:=B-D*e
  have hv:v ∈ Ioo A B:=by
    dsimp [v]
    exact ⟨by linarith [(lt_div_iff₀ hD).1 he.2],by linarith [mul_pos hD he.1]⟩
  have hsD:D*s ∈ Ioo 0 1:=⟨mul_pos hD hs.1,by simpa [mul_comm] using (lt_div_iff₀ hD).1 hs.2⟩
  have hMap₁:D*s/D=s:=by field_simp
  have hMap₂:(v+(jB:ℝ))/D=B-e:=by
    apply (div_eq_iff hD.ne').2
    change D*B=B+jB at hjB
    dsimp [v];nlinarith
  have hz':physicalStrip hd c (D*s/D,(v+jB)/D) ∈ U:=by rw [hMap₁,hMap₂];exact hz
  have hReturn:=physical_digit_return G hsD.1 jB (v:=v)
  obtain ⟨_,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  have hw:physicalStrip hd c (D*s,v) ∈ sectorBelow hd c A B 1 q:=by
    refine ⟨hLeft ⟨(D*s,v),⟨hsD.1,hv⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (D*s,v))<1
    rw [physicalStrip_green hd G.hc hsD.1]
    exact hsD.2
  have hz'W:physicalStrip hd c (D*s/D,(v+jB)/D) ∈ narrowPuzzle hd c n A B:=by
    rw [Gate.narrowPuzzle_eq G]
    exact ⟨hz',by change (criticalIter d c)^[n] (physicalStrip hd c (D*s/D,(v+jB)/D)) ∈ sectorBelow hd c A B 1 q;rw [hReturn];exact hw⟩
  have hR:= (digit_strip_const G jB hsD hv).1 hz'W
  exact ⟨hjAB,⟨⟨le_rfl,hjAB.le⟩,hL⟩,⟨⟨hjAB.le,le_rfl⟩,hR⟩⟩

end GeneralMultibrot.ActualNarrowExtremeDigits
end PartActualNarrowExtremeDigits

section PartActualNarrowIteratedCore
/- Connected genuine iterated raw return domains at a trapped finite
critical orbit. The domain is not stipulated connected: at every
pullback step it follows from the one-critical actual raw-core
theorem. This retains the actual preimage component, not an abstract
symbolic allowable set. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCharacteristicSamples
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNarrowIteratedCore
set_option maxHeartbeats 2100000

def iteratedCore (F:ℂ→ℂ)(U R:Set ℂ):ℕ→Set ℂ
  | 0 =>R
  | j+1 =>U∩F⁻¹' iteratedCore F U R j


lemma iteratedCore_open {F:ℂ→ℂ}{U R:Set ℂ}(hF:Continuous F)(hU:IsOpen U)(hR:IsOpen R):
    ∀j:ℕ,IsOpen (iteratedCore F U R j):=by
  intro j
  induction j with
  | zero =>exact hR
  | succ j ih =>exact hU.inter (ih.preimage hF)

lemma iteratedCore_zero (F:ℂ→ℂ)(U R:Set ℂ):iteratedCore F U R 0=R:=rfl

theorem iteratedCore_membership (F:ℂ→ℂ)(U R:Set ℂ):
    ∀j:ℕ,∀z:ℂ,z ∈ iteratedCore F U R j↔(∀i<j,F^[i] z ∈ U)∧F^[j] z ∈ R:=by
  intro j
  induction j with
  | zero =>intro z;simp [iteratedCore]
  | succ j ih =>
    intro z
    change (z ∈ U∧F z ∈ iteratedCore F U R j)↔_
    rw [ih]
    constructor
    · rintro ⟨hz,hU,hR⟩
      refine ⟨?_,?_⟩
      · intro i hi
        cases i
        · exact hz
        · rw [iterate_succ_apply]
          exact hU _ (by omega)
      · simpa only [iterate_succ_apply] using hR
    · rintro ⟨hU,hR⟩
      refine ⟨hU 0 (by omega),?_,?_⟩
      · intro i hi
        simpa only [iterate_succ_apply] using hU (i+1) (by omega)
      · simpa only [iterate_succ_apply] using hR

variable {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B H:ℝ}{P V:Set ℂ}
variable (G:Gate (n:=n) hd c q A B H P V)
include G

/-- The actual raw core lies in the inner characteristic side.
This is forced by its connectedness and its genuine old-ray sample. -/
theorem Gate.first_core_in_sector:
    backwardSource d c n 0 V q∩(((criticalIter d c)^[n])⁻¹' sectorBelow hd c A B H q)⊆sectorBelow hd c A B H q:=by
  obtain ⟨⟨z,hz,hzS⟩,_⟩:=actual_characteristic_backward_samples hd G.hn G.hc G.hAB G.hB1
    G.hH G.hA G.hB G.hAP G.hAM G.hFix G.hEx G.hVo G.hqV
  have hCon:=G.core_preconnected (k:=0) G.hn
  have hSide:=raw_core_in_sampled_side hCon
    (actual_characteristic_cut_avoid (H:=H) hd G.hc G.hA G.hB G.hAvoid (n-0)) hz hzS
  exact fun _ h =>⟨hSide h,G.phase_high_lt h.1⟩

/-- Every iterated core stays on the physical characteristic side
and strictly inside the enlarged actual target. -/
theorem Gate.iteratedCore_sector :
    ∀j:ℕ,iteratedCore ((criticalIter d c)^[n]) (backwardSource d c n 0 V q) (sectorBelow hd c A B H q) j⊆
      sectorBelow hd c A B H q:=by
  intro j
  induction j with
  | zero =>exact subset_rfl
  | succ j ih =>
    exact fun _ h =>Gate.first_core_in_sector G ⟨h.1,ih h.2⟩

/-- In the actual finite critical trap, all iterated raw cores
are connected and open. This is an actual degree-general
polynomial return rather than an assumed tuning model. -/
theorem Gate.iteratedCore_connected (l:ℕ)
    (hTrap:∀j<l,c ∈ iteratedCore ((criticalIter d c)^[n]) (backwardSource d c n 0 V q) (sectorBelow hd c A B H q) j):
    ∀j ≤ l,IsPreconnected (iteratedCore ((criticalIter d c)^[n]) (backwardSource d c n 0 V q) (sectorBelow hd c A B H q) j):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let U:=backwardSource d c n 0 V q
  let R:=sectorBelow hd c A B H q
  let W:=iteratedCore F U R
  obtain ⟨hO,_,_,_,_,_⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  have hG:Continuous (fun z:ℂ =>greenPotential d c z):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hRo:IsOpen R:=hO.inter (isOpen_lt hG continuous_const)
  have hWopen:=iteratedCore_open (return_continuous d c n) (G.phase_open 0) hRo
  intro j
  induction j with
  | zero =>intro h;exact actual_truncated_left_sector_preconnected hd G.hc G.hAB G.hB1 G.hH G.landingA G.landingB
  | succ j ih =>
    intro h
    change IsPreconnected (U∩F⁻¹' W j)
    have hCore:=backward_raw_core_connected (n:=n) (k:=0) hd c q G.hVo G.hVc G.hVb G.hVf G.hFix G.hqV G.hn
      (fun i hi hin =>G.hEarlier i hi hin) (hWopen j) (ih (by omega)) (hTrap j (by omega))
      ((Gate.iteratedCore_sector G j).trans G.hRV)
    simpa only [Nat.sub_zero] using hCore

/-- Actual equality with the connected component of the FULL
iterated polynomial preimage. Nested source membership is forced
by connectedness of polynomial images and compact-source
component selection; no circular copy connectivity is used. -/
theorem Gate.iteratedCore_component (l:ℕ)
    (hTrap:∀j<l,c ∈ iteratedCore ((criticalIter d c)^[n]) (backwardSource d c n 0 V q) (sectorBelow hd c A B H q) j):
    ∀j ≤ l,∀a ∈ iteratedCore ((criticalIter d c)^[n]) (backwardSource d c n 0 V q) (sectorBelow hd c A B H q) j,
      iteratedCore ((criticalIter d c)^[n]) (backwardSource d c n 0 V q) (sectorBelow hd c A B H q) j=
        connectedComponentIn (((criticalIter d c)^[n*j])⁻¹' sectorBelow hd c A B H q) a:=by
  let f:=criticalIter d c
  let F:=f^[n]
  let U:=backwardSource d c n 0 V q
  let R:=sectorBelow hd c A B H q
  let W:=iteratedCore F U R
  have hCon:=Gate.iteratedCore_connected G l hTrap
  have hWV:∀j,W j⊆V:=fun j =>(Gate.iteratedCore_sector G j).trans G.hRV
  intro j
  induction j with
  | zero =>
    intro h a ha
    change a ∈ R at ha
    change R=connectedComponentIn (f^[n*0]⁻¹' R) a
    rw [Nat.mul_zero,iterate_zero];change R=connectedComponentIn R a
    exact subset_antisymm ((hCon 0 (by omega)).subset_connectedComponentIn ha subset_rfl) (connectedComponentIn_subset _ _)
  | succ j ih =>
    intro hj a ha
    change a ∈ U∩F⁻¹' W j at ha
    let C:=connectedComponentIn (F^[j+1]⁻¹' R) a
    have hE:f^[n*(j+1)]=F^[j+1]:=by exact iterate_mul f n (j+1)
    change W (j+1)=connectedComponentIn (f^[n*(j+1)]⁻¹' R) a
    rw [hE]
    change W (j+1)=C
    have hSub:W (j+1)⊆F^[j+1]⁻¹' R:=fun z hz =>((iteratedCore_membership F U R (j+1) z).1 hz).2
    apply subset_antisymm ((hCon _ hj).subset_connectedComponentIn ha hSub)
    have hFC:IsPreconnected (F '' C):=isPreconnected_connectedComponentIn.image _ (return_continuous d c n).continuousOn
    have hFCsub:F '' C⊆F^[j]⁻¹' R:=by
      rintro _ ⟨z,hz,rfl⟩
      change F^[j] (F z) ∈ R
      rw [←iterate_succ_apply]
      exact connectedComponentIn_subset (F^[j+1]⁻¹' R) a hz
    have haC:a ∈ C:=mem_connectedComponentIn (hSub ha)
    have hFCa:F a ∈ F '' C:=mem_image_of_mem F haC
    have hFCW:F '' C⊆W j:=by
      have hh:W j=connectedComponentIn (F^[j]⁻¹' R) (F a):=by
        simpa only [iterate_mul] using ih (by omega) (F a) ha.2
      rw [hh]
      exact hFC.subset_connectedComponentIn hFCa hFCsub
    have hCV:C⊆F⁻¹' V:=fun z hz =>hWV j (hFCW (mem_image_of_mem F hz))
    have hCU:C⊆U:=by
      have hEq:U=connectedComponentIn (F⁻¹' V) a:=connectedComponentIn_eq ha.1
      rw [hEq]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn haC hCV
    exact fun z hz =>⟨hCU hz,hFCW (mem_image_of_mem F hz)⟩

end GeneralMultibrot.ActualNarrowIteratedCore
end PartActualNarrowIteratedCore

section PartActualNarrowAngularIteration
/- Symbolic affine intervals are derived from, and equivalent to,
actual positive portions of iterated raw cores. The correspondence
uses exact Green rescaling at every iterate, with no hidden
connectedness assumption in the angular statement. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowAllowedDigits GeneralMultibrot.ActualNarrowFixedStrips
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowIteratedCore
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualTubeSheetSelection
namespace GeneralMultibrot.ActualNarrowAngularIteration
set_option maxHeartbeats 2300000

/-- The normalized open angular intervals of j genuine allowed
blocks, using exactly the integer labels of the physical source. -/
def angularCore (D A B:ℝ)(S:Set ℤ):ℕ→Set ℝ
  | 0 =>Ioo A B
  | j+1 =>⋃i:S,(fun v:ℝ =>(v+(i.val:ℝ))/D) '' angularCore D A B S j

theorem angularCore_subset {D A B:ℝ}{S:Set ℤ}(hD:0<D){jA jB:ℤ}
    (hA:D*A=A+jA)(hB:D*B=B+jB)(hS:S⊆Icc jA jB):
    ∀j,angularCore D A B S j⊆Ioo A B:=by
  intro j
  induction j with
  | zero =>exact subset_rfl
  | succ j ih =>
    rintro θ h
    obtain ⟨i,v,hv,rfl⟩:=mem_iUnion.1 h
    have hvAB:=ih hv
    have hi:=hS i.2
    have hiA:(jA:ℝ) ≤ i.val:=by exact_mod_cast hi.1
    have hiB:(i.val:ℝ) ≤ jB:=by exact_mod_cast hi.2
    exact ⟨(lt_div_iff₀ hD).2 (by linarith [hvAB.1]),(div_lt_iff₀ hD).2 (by linarith [hvAB.2])⟩

/-- Exact mathematical equivalence between positive actual
iterated-source membership and the finite allowed angular blocks.
The terminal source is still the genuine polynomial preimage core;
it need not be connected unless the finite critical trap holds. -/
theorem actual_iterated_angular_core {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){jA jB:ℤ}
    (hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB):
    ∀j:ℕ,∀{s θ:ℝ},s ∈ Ioo 0 (1/((d:ℝ)^n)^j)→θ ∈ Ioo A B→
      (physicalStrip hd c (s,θ) ∈ iteratedCore ((criticalIter d c)^[n]) (backwardSource d c n 0 V q) (sectorBelow hd c A B 1 q) j↔
      θ ∈ angularCore ((d:ℝ)^n) A B (allowedDigits hd c n A B jA jB) j):=by
  let D:ℝ:=(d:ℝ)^n
  let S:=allowedDigits hd c n A B jA jB
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let U:=backwardSource d c n 0 V q
  let R:=sectorBelow hd c A B 1 q
  let W:=iteratedCore F U R
  have hD:0<D:=by positivity
  have hD1:1 ≤ D:=one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hW:=Gate.iteratedCore_sector G
  have hS:S⊆Icc jA jB:=fun _ h =>h.1
  have hAng:=angularCore_subset hD hjA hjB hS
  obtain ⟨_,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  intro j
  induction j with
  | zero =>
    intro s θ hs hθ
    refine ⟨fun _=>hθ,fun _=>?_⟩
    change physicalStrip hd c (s,θ) ∈ R
    refine ⟨hLeft ⟨(s,θ),⟨hs.1,hθ⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (s,θ))<1
    rw [physicalStrip_green hd G.hc hs.1]
    simpa using hs.2
  | succ j ih =>
    intro s θ hs hθ
    have hHeight:D*s ∈ Ioo 0 (1/D^j):=by
      refine ⟨mul_pos hD hs.1,?_⟩
      have h:=hs.2
      change s<1/D^(j+1) at h
      rw [pow_succ,div_mul_eq_div_div] at h
      exact (mul_comm s D) ▸ (lt_div_iff₀ hD).1 h
    have hHeight1:s ∈ Ioo 0 (1/D):=by
      refine ⟨hs.1,hs.2.trans_le ?_⟩
      apply one_div_le_one_div_of_le hD
      calc D=D*1:=by ring
           _ ≤ D*D^j:=mul_le_mul_of_nonneg_left (one_le_pow₀ hD1) hD.le
           _=D^(j+1):=by rw [pow_succ,mul_comm]
    change (physicalStrip hd c (s,θ) ∈ U∩F⁻¹' W j)↔θ ∈ angularCore D A B S (j+1)
    constructor
    · intro hx
      have hCore:physicalStrip hd c (s,θ) ∈ narrowPuzzle hd c n A B:=by
        rw [Gate.narrowPuzzle_eq G]
        exact ⟨hx.1,hW j hx.2⟩
      obtain ⟨i,hi,hiAng⟩:=(actual_narrow_strip_membership G hjA hjB hHeight1 hθ).1 hCore
      let v:=D*θ-i
      have hv:v ∈ Ioo A B:=by
        exact ⟨by dsimp [v];linarith [(div_lt_iff₀ hD).1 hiAng.1],by dsimp [v];linarith [(lt_div_iff₀ hD).1 hiAng.2]⟩
      have hMap:F (physicalStrip hd c (s,θ))=physicalStrip hd c (D*s,v):=by
        rw [show F=(criticalIter d c)^[n] from rfl,physicalStrip_iterate hd G.hc hs.1 n]
        change physicalStrip hd c (D*s,D*θ)=_
        rw [show D*θ=v+(i:ℝ) by dsimp [v];ring,physical_turn]
      have hvW:physicalStrip hd c (D*s,v) ∈ W j:=by rw [←hMap];exact hx.2
      have hvAng:=ih hHeight hv |>.1 hvW
      exact mem_iUnion.2 ⟨⟨i,hi⟩,v,hvAng,(div_eq_iff hD.ne').2 (by dsimp [v];ring)⟩
    · intro hx
      obtain ⟨i,v,hv,rfl⟩:=mem_iUnion.1 hx
      have hvAB:=hAng j hv
      have hAngI:((v+(i.val:ℝ))/D) ∈ Ioo ((A+(i.val:ℝ))/D) ((B+(i.val:ℝ))/D):=
        ⟨(div_lt_div_iff_of_pos_right hD).2 (by linarith [hvAB.1]),(div_lt_div_iff_of_pos_right hD).2 (by linarith [hvAB.2])⟩
      have hxW:physicalStrip hd c (s,(v+(i.val:ℝ))/D) ∈ narrowPuzzle hd c n A B:=
        (actual_narrow_strip_membership G hjA hjB hHeight1 hθ).2 ⟨i.val,i.2,hAngI⟩
      rw [Gate.narrowPuzzle_eq G] at hxW
      refine ⟨hxW.1,?_⟩
      have hvW:physicalStrip hd c (D*s,v) ∈ W j:=(ih hHeight hvAB).2 hv
      change F (physicalStrip hd c (s,(v+(i.val:ℝ))/D)) ∈ W j
      rw [show F=(criticalIter d c)^[n] from rfl,physicalStrip_iterate hd G.hc hs.1 n]
      change physicalStrip hd c (D*s,D*((v+(i.val:ℝ))/D)) ∈ W j
      rw [show D*((v+(i.val:ℝ))/D)=v+i.val by field_simp,physical_turn]
      exact hvW

end GeneralMultibrot.ActualNarrowAngularIteration
end PartActualNarrowAngularIteration

section PartActualNarrowWordGap
/- Exact finite new gaps of the allowed affine angular intervals.
The words are just finite integer lists of genuine strip digits.
Sibling gaps are separated by actual interval inequalities, not
by an assumed tuning homeomorphism. -/
open Set Filter Topology Metric Function
open GeneralMultibrot.ActualNarrowAngularIteration
namespace GeneralMultibrot.ActualNarrowWordGap
set_option maxHeartbeats 1800000

def wordAngle (D:ℝ):List ℤ→ℝ→ℝ
  | [],t =>t
  | i::w,t =>(wordAngle D w t+i)/D

lemma wordAngle_nil (D t:ℝ):wordAngle D [] t=t:=rfl

lemma wordAngle_append {D:ℝ} (w v:List ℤ)(t:ℝ):
    wordAngle D (w++v) t=wordAngle D w (wordAngle D v t):=by
  induction w with
  | nil =>rfl
  | cons i w ih =>simp only [List.cons_append,wordAngle,ih]

lemma wordAngle_increasing {D:ℝ}(hD:0<D)(w:List ℤ):
    StrictMono (wordAngle D w):=by
  induction w with
  | nil =>exact strictMono_id
  | cons i w ih =>intro a b h;change (wordAngle D w a+i)/D<(wordAngle D w b+i)/D;exact (div_lt_div_iff_of_pos_right hD).2 (by linarith [ih h])

lemma wordAngle_continuous {D:ℝ}(w:List ℤ):
    Continuous (wordAngle D w):=by
  induction w with
  | nil =>exact continuous_id
  | cons i w ih =>exact (ih.add continuous_const).div_const _

lemma wordAngle_open_interval {D A B:ℝ}{S:Set ℤ}(hD:0<D){jA jB:ℤ}
    (hA:D*A=A+jA)(hB:D*B=B+jB)(hS:S⊆Icc jA jB)
    (w:List ℤ)(hw:∀i ∈ w,i ∈ S){t:ℝ}(ht:t ∈ Ioo A B):
    wordAngle D w t ∈ Ioo A B:=by
  induction w with
  | nil =>exact ht
  | cons i w ih =>
    have hi:=hS (hw i (by simp))
    have hwt:=ih (fun j hj =>hw j (List.mem_cons_of_mem _ hj))
    have hLow:(jA:ℝ) ≤ i:=by exact_mod_cast hi.1
    have hHigh:(i:ℝ) ≤ jB:=by exact_mod_cast hi.2
    change (wordAngle D w t+(i:ℝ))/D ∈ Ioo A B
    exact ⟨(lt_div_iff₀ hD).2 (by linarith [hwt.1]),(div_lt_iff₀ hD).2 (by linarith [hwt.2])⟩

lemma wordAngle_angularCore {D A B:ℝ}{S:Set ℤ}
    (w:List ℤ)(hw:∀i ∈ w,i ∈ S){t:ℝ}(ht:t ∈ Ioo A B):
    wordAngle D w t ∈ angularCore D A B S w.length:=by
  induction w with
  | nil =>exact ht
  | cons i w ih =>
    change (wordAngle D w t+(i:ℝ))/D ∈ ⋃j:S,(fun v:ℝ =>(v+(j.val:ℝ))/D) '' angularCore D A B S w.length
    exact mem_iUnion.2 ⟨⟨i,hw i (by simp)⟩,wordAngle D w t,ih (fun j hj =>hw j (List.mem_cons_of_mem _ hj)),rfl⟩

lemma sibling_bounds {D A B:ℝ}{S:Set ℤ}(hD:0<D)(hAB:A<B)(hB1:B<A+1)
    {jA jB i j:ℤ}(hA:D*A=A+jA)(hB:D*B=B+jB)(hS:S⊆Icc jA jB)
    (hi:i ∈ S)(hj:j ∈ S)(hij:i<j):
    A<(B+(i:ℝ))/D∧(B+(i:ℝ))/D<(A+(j:ℝ))/D∧(A+(j:ℝ))/D<B:=by
  have hiA:(jA:ℝ) ≤ i:=by exact_mod_cast (hS hi).1
  have hjB:(j:ℝ) ≤ jB:=by exact_mod_cast (hS hj).2
  have hdist:(i:ℝ)+1 ≤ j:=by exact_mod_cast (show i+1 ≤ j by omega)
  exact ⟨(lt_div_iff₀ hD).2 (by linarith),(div_lt_div_iff_of_pos_right hD).2 (by linarith),(div_lt_iff₀ hD).2 (by linarith)⟩

/-- The latest new sibling gap after any selected prefix has no
point whatsoever of the full next-depth allowed angular set. -/
theorem actual_word_new_gap_disjoint {D A B:ℝ}{S:Set ℤ}(hD:0<D)(hAB:A<B)(hB1:B<A+1)
    {jA jB i j:ℤ}(hA:D*A=A+jA)(hB:D*B=B+jB)(hS:S⊆Icc jA jB)
    (hi:i ∈ S)(hj:j ∈ S)(hij:i<j)(hNext:∀k ∈ S,¬(i<k∧k<j))
    (w:List ℤ)(hw:∀i ∈ w,i ∈ S):
    Disjoint (Ioo (wordAngle D (w++[i]) B) (wordAngle D (w++[j]) A))
      (angularCore D A B S (w.length+1)):=by
  have hBounds:=sibling_bounds hD hAB hB1 hA hB hS hi hj hij
  have hAng:=angularCore_subset hD hA hB hS
  induction w with
  | nil =>
    apply disjoint_left.2
    intro θ hθ hC
    change θ ∈ ⋃k:S,(fun v:ℝ =>(v+(k.val:ℝ))/D) '' Ioo A B at hC
    obtain ⟨k,v,hv,he⟩:=mem_iUnion.1 hC
    change (B+(i:ℝ))/D<θ∧θ<(A+(j:ℝ))/D at hθ
    have hL:B+(i:ℝ)<v+k.val:=by rw [←he] at hθ;exact (div_lt_div_iff_of_pos_right hD).1 hθ.1
    have hR:v+(k.val:ℝ)<A+j:=by rw [←he] at hθ;exact (div_lt_div_iff_of_pos_right hD).1 hθ.2
    have hki:i<k.val:=by
      by_contra! h
      have hh:(k.val:ℝ) ≤ i:=by exact_mod_cast h
      linarith [hv.2]
    have hkj:k.val<j:=by
      by_contra! h
      have hh:(j:ℝ) ≤ k.val:=by exact_mod_cast h
      linarith [hv.1]
    exact hNext k.val k.2 ⟨hki,hkj⟩
  | cons l w ih =>
    apply disjoint_left.2
    intro θ hθ hC
    have hl:=hw l (by simp)
    have hw':∀t ∈ w,t ∈ S:=fun t ht =>hw t (List.mem_cons_of_mem l ht)
    have hα:wordAngle D (w++[i]) B ∈ Ioo A B:=by
      rw [wordAngle_append]
      exact wordAngle_open_interval hD hA hB hS w hw' ⟨hBounds.1,hBounds.2.1.trans hBounds.2.2⟩
    have hβ:wordAngle D (w++[j]) A ∈ Ioo A B:=by
      rw [wordAngle_append]
      exact wordAngle_open_interval hD hA hB hS w hw' ⟨hBounds.1.trans hBounds.2.1,hBounds.2.2⟩
    change θ ∈ ⋃k:S,(fun v:ℝ =>(v+(k.val:ℝ))/D) '' angularCore D A B S (w.length+1) at hC
    obtain ⟨k,v,hv,he⟩:=mem_iUnion.1 hC
    have hvAB:=hAng _ hv
    change (wordAngle D (w++[i]) B+(l:ℝ))/D<θ∧θ<(wordAngle D (w++[j]) A+(l:ℝ))/D at hθ
    rw [←he] at hθ
    have hLo:= (div_lt_div_iff_of_pos_right hD).1 hθ.1
    have hHi:= (div_lt_div_iff_of_pos_right hD).1 hθ.2
    have hkl:k.val=l:=by
      rcases lt_trichotomy k.val l with hk|hk|hk
      · have hh:(k.val:ℝ)+1 ≤ l:=by exact_mod_cast (show k.val+1 ≤ l by omega)
        linarith [hα.1,hvAB.2]
      · exact hk
      · have hh:(l:ℝ)+1 ≤ k.val:=by exact_mod_cast (show l+1 ≤ k.val by omega)
        linarith [hβ.2,hvAB.1]
    rw [hkl] at hLo hHi
    exact disjoint_left.1 (ih hw') (show v ∈ Ioo (wordAngle D (w++[i]) B) (wordAngle D (w++[j]) A) from ⟨by linarith,by linarith⟩) hv

/-- The two actual adjacent selected open intervals approach both
ends of each new gap. Every positive angular neighborhood contains
a true allowed angle on its respective side. -/
theorem actual_word_gap_adjacent_samples {D A B:ℝ}{S:Set ℤ}(hD:0<D)(hAB:A<B)
    (w:List ℤ){i j:ℤ}(hw:∀k ∈ w,k ∈ S)(hi:i ∈ S)(hj:j ∈ S):
    (∀ε>0,∃θ ∈ Ioo (wordAngle D (w++[i]) B-ε) (wordAngle D (w++[i]) B),
      θ ∈ angularCore D A B S (w.length+1))∧
    (∀ε>0,∃θ ∈ Ioo (wordAngle D (w++[j]) A) (wordAngle D (w++[j]) A+ε),
      θ ∈ angularCore D A B S (w.length+1)):=by
  constructor
  · intro ε hε
    let L:=w++[i]
    have hL:∀k ∈ L,k ∈ S:=by
      intro k hk
      change k ∈ w++[i] at hk
      rcases List.mem_append.1 hk with hk|hk
      · exact hw k hk
      · have h:k=i:=by simpa using hk
        rwa [h]
    have hCont:= (wordAngle_continuous (D:=D) L).continuousAt (x:=B)
    have hNear:∀ᶠ t in 𝓝[<] B,wordAngle D L t ∈ Ioo (wordAngle D L B-ε) (wordAngle D L B+ε):=
      (hCont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioo_mem_nhds (by linarith) (by linarith))
    have hInt:∀ᶠ t in 𝓝[<] B,t ∈ Ioo A B:=Ioo_mem_nhdsLT hAB
    obtain ⟨t,ht,ht'⟩:=(hInt.and hNear).exists
    have hW:=wordAngle_angularCore (D:=D) (A:=A) (B:=B) (S:=S) L hL ht
    refine ⟨wordAngle D L t,⟨ht'.1,wordAngle_increasing hD L ht.2⟩,?_⟩
    simpa [L] using hW
  · intro ε hε
    let L:=w++[j]
    have hL:∀k ∈ L,k ∈ S:=by
      intro k hk
      change k ∈ w++[j] at hk
      rcases List.mem_append.1 hk with hk|hk
      · exact hw k hk
      · have h:k=j:=by simpa using hk
        rwa [h]
    have hCont:= (wordAngle_continuous (D:=D) L).continuousAt (x:=A)
    have hNear:∀ᶠ t in 𝓝[>] A,wordAngle D L t ∈ Ioo (wordAngle D L A-ε) (wordAngle D L A+ε):=
      (hCont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioo_mem_nhds (by linarith) (by linarith))
    have hInt:∀ᶠ t in 𝓝[>] A,t ∈ Ioo A B:=Ioo_mem_nhdsGT hAB
    obtain ⟨t,ht,ht'⟩:=(hInt.and hNear).exists
    have hW:=wordAngle_angularCore (D:=D) (A:=A) (B:=B) (S:=S) L hL ht
    refine ⟨wordAngle D L t,⟨wordAngle_increasing hD L ht.1,ht'.2⟩,?_⟩
    simpa [L] using hW

end GeneralMultibrot.ActualNarrowWordGap
end PartActualNarrowWordGap

section PartActualNarrowGapMate
/- A genuine right-endpoint boundary ray of an arbitrary actual
regular preimage component has its A-arm mate at the next selected
left strip, regardless of the degree of the return or number of
selected boundary vertices. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRawBoundaryPairs GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.DynamicalRays
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualNarrowGapMate
set_option maxHeartbeats 2400000

/-- A left boundary ray of a literal lift strip, approaching a
regular marked source vertex, forces the entire adjacent physical
strip into that very actual connected component. -/
theorem actual_lift_left_strip_of_contact {d m:ℕ}(hd:2 ≤ d){c q a z:ℂ}
    (hc:c ∈ multibrotSet d){A B H θ:ℝ}(hAB:A<B)(hB1:B<A+1)(hH:0<H)
    (hA:Tendsto (fun t =>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun t =>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 q))
    (hReg:q∉criticalValueSet d c m)
    (hθ:Tendsto (fun t =>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 z))
    (hPow:(phaseAngle θ)^(d^m)=phaseAngle A)
    (hzF:(criticalIter d c)^[m] z=q)
    (hz:z ∈ closure (connectedComponentIn (((criticalIter d c)^[m])⁻¹' sectorBelow hd c A B H q) a)):
    physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^m)×ˢ Ioo θ (θ+(B-A)/(d:ℝ)^m))⊆
      connectedComponentIn (((criticalIter d c)^[m])⁻¹' sectorBelow hd c A B H q) a:=by
  let D:ℝ:=(d:ℝ)^m
  let F:ℂ→ℂ:=(criticalIter d c)^[m]
  let V:=sectorBelow hd c A B H q
  let W:=connectedComponentIn (F⁻¹' V) a
  let E:=physicalStrip hd c '' (Ioo 0 (H/D)×ˢ Ioo θ (θ+(B-A)/D))
  have hD:0<D:=by dsimp [D];positivity
  have hDθ:phaseAngle (D*θ)=phaseAngle A:=by rw [show D=(d^m:ℕ) by simp [D],phaseAngle_pow];exact hPow
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hDθ
  have hMap(s v:ℝ)(hs:0<s):F (physicalStrip hd c (s,v))=physicalStrip hd c (D*s,A+D*(v-θ)):=by
    rw [show F=(criticalIter d c)^[m] from rfl,physicalStrip_iterate hd hc hs m]
    change physicalStrip hd c (D*s,D*v)=_
    have h:=physical_turn hd c (D*s) (A+D*(v-θ)) j
    rw [show A+D*(v-θ)+(j:ℝ)=D*v by nlinarith] at h
    exact h
  obtain ⟨_,_,hDis,_,hLeft,hRight⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  have hEcon:IsPreconnected E:=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono (fun _ h =>h.1.1))
  have hEV:E⊆F⁻¹' V:=by
    rintro _ ⟨⟨s,v⟩,⟨hs,hv⟩,rfl⟩
    change F (physicalStrip hd c (s,v)) ∈ V
    rw [hMap _ _ hs.1]
    have hS:D*s>0:=mul_pos hD hs.1
    refine ⟨hLeft ⟨(D*s,A+D*(v-θ)),⟨hS,?_⟩,rfl⟩,?_⟩
    · constructor
      · linarith [mul_pos hD (sub_pos.mpr hv.1)]
      · have h:v-θ<(B-A)/D:=by linarith [hv.2]
        nlinarith [(lt_div_iff₀ hD).1 h]
    · change greenPotential d c (physicalStrip hd c (D*s,A+D*(v-θ)))<H
      rw [physicalStrip_green hd hc hS]
      simpa [mul_comm] using (lt_div_iff₀ hD).1 hs.2
  let t:=H/(2*D)
  have ht:0<t:=by dsimp [t];positivity
  have htD:t<H/D:=by dsimp [t];rw [div_lt_div_iff₀ (by positivity) hD];nlinarith
  have hdt:D*t ≤ H:=by dsimp [t];field_simp;linarith
  have hAphase:stripExp (0,A)=phaseAngle A:=by
    unfold stripExp stripComplex phaseAngle
    congr 1;apply Complex.ext <;> simp
  have hθL:Tendsto (rayPt (ActualRawBoundaryPairs.χ d hd) c (phaseAngle θ)) (𝓝[>]0) (𝓝 z):=by
    simpa only [physicalStrip_eq_angle_ray] using hθ
  have hLift:=capture_completed_ray_lift hd hc hH hAB hB1 hA hB hReg
    (u:=phaseAngle θ) (v:=phaseAngle A) (a:=a) (x:=z)
    (norm_phaseAngle θ) hPow (Or.inl hAphase.symm) hzF hθL ht.le hdt
    ⟨z,⟨0,⟨le_rfl,ht.le⟩,by simp [extendLanding]⟩,hz⟩
  have htW:physicalStrip hd c (t,θ) ∈ closure W:=by
    have he:=hLift ⟨t,⟨ht.le,le_rfl⟩,rfl⟩
    simpa [extendLanding,ht,physicalStrip_eq_angle_ray] using he
  let δ:=min ((B-A)/(2*D)) ((1-(B-A))/(2*D))
  have hδ0:0<δ:=lt_min (by positivity [sub_pos.mpr hAB]) (div_pos (by linarith) (by positivity))
  have hδ₁:δ ≤ (B-A)/(2*D):=min_le_left .. 
  have hδ₂:δ ≤ (1-(B-A))/(2*D):=min_le_right ..
  let P:=physicalStrip hd c '' (Ioo 0 (H/D) ×ˢ Ioo (θ-δ) (θ+δ))
  have hPo:IsOpen P:=physicalStrip_open_image hd hc (isOpen_Ioo.prod isOpen_Ioo) (fun _ h =>h.1.1)
  have hPt:physicalStrip hd c (t,θ) ∈ P:=⟨(t,θ),⟨⟨ht,htD⟩,by constructor <;> linarith⟩,rfl⟩
  obtain ⟨w,hwP,hwW⟩:=mem_closure_iff.1 htW P hPo hPt
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩:=hwP
  change u ∈ Ioo 0 (H/D) at hu
  change v ∈ Ioo (θ-δ) (θ+δ) at hv
  have hFz:F (physicalStrip hd c (u,v)) ∈ V:=connectedComponentIn_subset (F⁻¹' V) a hwW
  rw [hMap u v hu.1] at hFz
  have hvθ:θ<v:=by
    by_contra! h
    rcases h.lt_or_eq with hlt|he
    · have hSmall:D*δ ≤ (1-(B-A))/2:=by
        have e:=mul_le_mul_of_nonneg_left hδ₂ hD.le
        convert e using 1 <;> field_simp
      have hAng:A+D*(v-θ)+1 ∈ Ioo B (A+1):=by
        have hMin:=mul_lt_mul_of_pos_left (show -δ<v-θ by linarith [hv.1]) hD
        have hMax:=mul_neg_of_pos_of_neg hD (sub_neg.mpr hlt)
        constructor <;> linarith
      have hOpp:=hRight ⟨(D*u,A+D*(v-θ)+1),⟨mul_pos hD hu.1,hAng⟩,rfl⟩
      have hTurn:=physical_turn hd c (D*u) (A+D*(v-θ)) 1
      simp only [Int.cast_one] at hTurn
      exact disjoint_left.1 hDis hFz.1 (hTurn ▸ hOpp)
    · rw [he,sub_self,mul_zero,add_zero] at hFz
      have hRay:physicalStrip hd c (D*u,A) ∈ actualClosedRay hd c A q:=
        ⟨D*u,(mul_pos hD hu.1).le,by simp [completedRay,extendLanding,mul_pos hD hu.1]⟩
      exact connectedComponentIn_subset _ _ hFz.1 (Or.inl hRay)
  have hvB:v<θ+(B-A)/D:=by
    rw [show (B-A)/(2*D)=(B-A)/D/2 by field_simp] at hδ₁
    have hPos:0<(B-A)/D:=div_pos (sub_pos.mpr hAB) hD
    linarith [hv.2]
  have hwE:physicalStrip hd c (u,v) ∈ E:=⟨(u,v),⟨hu,⟨hvθ,hvB⟩⟩,rfl⟩
  have he:=hEcon.subset_connectedComponentIn hwE hEV
  rwa [←connectedComponentIn_eq hwW] at he

/-- A physical B-arm at the right end of an actual selected strip
has a true co-landed A-arm at the next exterior component. The
forbidden angular gap between them contains no positive point of
this connected component. -/
theorem actual_right_gap_mate {d m:ℕ}(hd:2 ≤ d){c q a z:ℂ}
    (hc:c ∈ multibrotSet d){A B H α:ℝ}(hAB:A<B)(hB1:B<A+1)(hH:0<H)
    (hA:Tendsto (fun t =>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun t =>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 q))
    (hReg:q∉criticalValueSet d c m)
    (hα:Tendsto (fun t =>physicalStrip hd c (t,α)) (𝓝[>]0) (𝓝 z))
    (hPow:(phaseAngle α)^(d^m)=phaseAngle B)
    (hzF:(criticalIter d c)^[m] z=q)
    (hz:z ∈ closure (connectedComponentIn (((criticalIter d c)^[m])⁻¹' sectorBelow hd c A B H q) a))
    (hLeft:∀ε>0,∃s ∈ Ioo 0 (H/(d:ℝ)^m),∃θ ∈ Ioo (α-ε) α,
      physicalStrip hd c (s,θ) ∈ connectedComponentIn (((criticalIter d c)^[m])⁻¹' sectorBelow hd c A B H q) a):
    ∃β:ℝ,α<β∧β<α+1∧(phaseAngle β)^(d^m)=phaseAngle A∧
      Tendsto (fun t =>physicalStrip hd c (t,β)) (𝓝[>]0) (𝓝 z)∧
      Disjoint (exteriorSector hd c α β) (connectedComponentIn (((criticalIter d c)^[m])⁻¹' sectorBelow hd c A B H q) a)∧
      physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^m)×ˢ Ioo β (β+(B-A)/(d:ℝ)^m))⊆
        connectedComponentIn (((criticalIter d c)^[m])⁻¹' sectorBelow hd c A B H q) a:=by
  let W:=connectedComponentIn (((criticalIter d c)^[m])⁻¹' sectorBelow hd c A B H q) a
  have hAL:Tendsto (rayPt (ActualRawBoundaryPairs.χ d hd) c (phaseAngle A)) (𝓝[>]0) (𝓝 q):=by
    simpa only [physicalStrip_eq_angle_ray] using hA
  obtain ⟨e,he⟩:=exact_iterate_landing_preimages hd (globalChart d hd) hc (norm_phaseAngle A) m hReg hAL
  let u:=e.symm ⟨z,hzF⟩
  have hu:‖(u:ℂ)‖=1:=by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num:(0:ℝ) ≤ 1) (pow_ne_zero m (by omega:d ≠ 0))).1
    rw [←norm_pow,u.2,norm_phaseAngle,one_pow]
  obtain ⟨b,hb⟩:=exists_real_angle hu
  obtain ⟨j,hjb,hjb1⟩:=normalize_angle_interval α b
  let β:=b+j
  have hβu:phaseAngle β=(u:ℂ):=((phaseAngle_eq_iff).2 ⟨j,rfl⟩).trans hb
  have hβPow:(phaseAngle β)^(d^m)=phaseAngle A:=by rw [hβu];exact u.2
  have hβ: Tendsto (fun t =>physicalStrip hd c (t,β)) (𝓝[>]0) (𝓝 z):=by
    rw [show (fun t =>physicalStrip hd c (t,β))=(rayPt (ActualRawBoundaryPairs.χ d hd) c (phaseAngle β)) by funext t;exact physicalStrip_eq_angle_ray hd c β t,hβu]
    simpa [u] using he u
  have hαβ:α<β:=by
    apply lt_of_le_of_ne hjb
    intro h
    change α=β at h
    have he:phaseAngle A=phaseAngle B:=by rw [←hβPow,←h,hPow]
    exact phaseAngle_ne_of_strict_turn hAB hB1 he
  have hWRight:physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^m)×ˢ Ioo β (β+(B-A)/(d:ℝ)^m))⊆W:=
    actual_lift_left_strip_of_contact hd hc hAB hB1 hH hA hB hReg hβ hβPow hzF hz
  have hCut:W⊆(actualClosedRay hd c α z∪actualClosedRay hd c β z)ᶜ:=by
    intro w hw h
    have hwF:(criticalIter d c)^[m] w ∈ sectorBelow hd c A B H q:=connectedComponentIn_subset (((criticalIter d c)^[m])⁻¹' sectorBelow hd c A B H q) a hw
    have hAφ:phaseAngle ((d:ℝ)^m*β)=phaseAngle A:=by
      rw [show (d:ℝ)^m=(d^m:ℕ) by norm_cast,phaseAngle_pow];exact hβPow
    have hBφ:phaseAngle ((d:ℝ)^m*α)=phaseAngle B:=by
      rw [show (d:ℝ)^m=(d^m:ℕ) by norm_cast,phaseAngle_pow];exact hPow
    obtain ⟨ja,hja⟩:=phaseAngle_eq_iff.1 hAφ
    obtain ⟨jb,hjb'⟩:=phaseAngle_eq_iff.1 hBφ
    have hContr (γ γ':ℝ)(k:ℤ)(hk:(d:ℝ)^m*γ=γ'+k)
        (hγ:γ'=A∨γ'=B)(hwγ:w ∈ actualClosedRay hd c γ z):False:=by
      obtain ⟨s,hs,he⟩:=hwγ
      by_cases hs0:s=0
      · subst s
        have hwz:w=z:=by simpa [completedRay,extendLanding] using he.symm
        rw [hwz,hzF] at hwF
        exact connectedComponentIn_subset _ _ hwF.1 (Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩)
      · have hpos:0<s:=lt_of_le_of_ne hs (Ne.symm hs0)
        have hwEq:physicalStrip hd c (s,γ)=w:=by simpa [completedRay,extendLanding,hpos] using he
        rw [←hwEq,physicalStrip_iterate hd hc hpos m,hk,physical_turn] at hwF
        have ht:0<(d:ℝ)^m*s:=by positivity
        have hr:physicalStrip hd c ((d:ℝ)^m*s,γ') ∈ actualClosedRay hd c γ' q:=
          ⟨_,ht.le,by simp [completedRay,extendLanding,ht]⟩
        rcases hγ with rfl|rfl
        · exact connectedComponentIn_subset _ _ hwF.1 (Or.inl hr)
        · exact connectedComponentIn_subset _ _ hwF.1 (Or.inr hr)
    rcases h with h|h
    · exact hContr α B jb hjb' (Or.inr rfl) h
    · exact hContr β A ja hja (Or.inl rfl) h
  obtain ⟨_,_,hDis,_,hIn,hOut⟩:=dynamical_ray_pair_two_components hd hc hαβ hjb1 hα hβ
  obtain ⟨s,hs,θ,hθ,hW⟩:=hLeft (α+1-β) (by linarith [hjb1])
  have hWside:physicalStrip hd c (s,θ) ∈ connectedComponentIn (actualClosedRay hd c α z∪actualClosedRay hd c β z)ᶜ
      (physicalStrip hd c (1,(β+α+1)/2)):=by
    have hS:physicalStrip hd c (s,θ+1) ∈ exteriorSector hd c β (α+1):=⟨(s,θ+1),⟨hs.1,⟨by linarith [hθ.1],by linarith [hθ.2]⟩⟩,rfl⟩
    have he:=physical_turn hd c s θ 1
    simp only [Int.cast_one] at he
    exact he ▸ hOut hS
  have hWs:W⊆connectedComponentIn (actualClosedRay hd c α z∪actualClosedRay hd c β z)ᶜ
      (physicalStrip hd c (1,(β+α+1)/2)):=by
    have hh:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hW hCut
    rwa [←connectedComponentIn_eq hWside] at hh
  exact ⟨β,hαβ,hjb1,hβPow,hβ,disjoint_left.2 (fun _ hE hW =>disjoint_left.1 hDis (hIn hE) (hWs hW)),hWRight⟩

end GeneralMultibrot.ActualNarrowGapMate
end PartActualNarrowGapMate

section PartActualNarrowEndpointCapture
/- Actual closed strip endpoint capture and interior-at-nonboundary
vertices. The hypotheses are genuine official raw puzzle returns;
no parameter tuning connectedness is invoked. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowFixedStrips
open GeneralMultibrot.ActualNarrowAllowedDigits GeneralMultibrot.ActualNarrowIteratedCore
open GeneralMultibrot.ActualRawBoundaryPairs GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.PeriodicParameterExclusion
namespace GeneralMultibrot.ActualNarrowEndpointCapture
set_option maxHeartbeats 1900000

variable {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}

/-- Every actual low ray at a closed selected strip angle belongs to
the closure of the physical narrow puzzle. This is an angular
approach inside the very actual component, even at critical
dynamical landing vertices. -/
theorem actual_closed_selected_ray (G:Gate (n:=n) hd c q A B 1 P V)
    {jA jB j:ℤ}(hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (hj:j ∈ allowedDigits hd c n A B jA jB)
    {s θ:ℝ}(hs:s ∈ Ioo 0 (1/(d:ℝ)^n))
    (hθ:θ ∈ Icc ((A+j)/(d:ℝ)^n) ((B+j)/(d:ℝ)^n)):
    physicalStrip hd c (s,θ) ∈ closure (narrowPuzzle hd c n A B):=by
  let D:ℝ:=(d:ℝ)^n
  let E:=Ioo ((A+j)/D) ((B+j)/D)
  let C:=narrowPuzzle hd c n A B
  have hD:0<D:=by positivity
  have hjL:(jA:ℝ) ≤ j:=by exact_mod_cast hj.1.1
  have hjR:(j:ℝ) ≤ jB:=by exact_mod_cast hj.1.2
  have hWidth:(A+(j:ℝ))/D<(B+(j:ℝ))/D:=(div_lt_div_iff_of_pos_right hD).2 (by linarith [G.hAB])
  have hE:E⊆Ioo A B:=by
    intro v hv
    have h1: A ≤ (A+(j:ℝ))/D:= (le_div_iff₀ hD).2 (by change D*A=A+jA at hjA;linarith)
    have h2:(B+(j:ℝ))/D ≤ B:=(div_le_iff₀ hD).2 (by change D*B=B+jB at hjB;linarith)
    exact ⟨h1.trans_lt hv.1,hv.2.trans_le h2⟩
  have hInto:(fun v =>physicalStrip hd c (s,v)) '' E⊆C:=by
    rintro _ ⟨v,hv,rfl⟩
    exact (actual_narrow_strip_membership G hjA hjB hs (hE hv)).2 ⟨j,hj,hv⟩
  have hCont:Continuous (fun v:ℝ =>physicalStrip hd c (s,v)):=by
    apply ContinuousOn.comp_continuous (continuousOn_physicalStrip hd G.hc)
      (continuous_const.prodMk continuous_id)
    intro v;exact hs.1
  have hcl:θ ∈ closure E:=by dsimp [E];rw [closure_Ioo hWidth.ne];exact hθ
  exact closure_mono hInto (mem_closure_image hCont.continuousAt hcl)

/-- Actual landing at any closed selected angle is necessarily
inside the closure of this physical puzzle. -/
theorem actual_closed_selected_landing (G:Gate (n:=n) hd c q A B 1 P V)
    {jA jB j:ℤ}(hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (hj:j ∈ allowedDigits hd c n A B jA jB)
    {θ:ℝ}(hθ:θ ∈ Icc ((A+j)/(d:ℝ)^n) ((B+j)/(d:ℝ)^n)){z:ℂ}
    (hLand:Tendsto (fun s =>physicalStrip hd c (s,θ)) (𝓝[>]0) (𝓝 z)):
    z ∈ closure (narrowPuzzle hd c n A B):=by
  apply isClosed_closure.mem_of_tendsto hLand
  filter_upwards [Ioo_mem_nhdsGT (show 0<1/(d:ℝ)^n by positivity)] with s hs
  exact actual_closed_selected_ray G hjA hjB hj hs hθ

/-- At a regular old mark, the only physical puzzle boundary
points in the filled Julia set are true preimages of that mark. -/
theorem actual_narrow_boundary_vertex (G:Gate (n:=n) hd c q A B 1 P V)
    (hReg:q∉criticalValueSet d c n)
    {z:ℂ}(hz:z ∈ frontier (narrowPuzzle hd c n A B))(hzK:z ∈ filledJuliaSet d c):
    (criticalIter d c)^[n] z=q:=by
  let W:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' sectorBelow hd c A B 1 q) (narrowSample hd c n A B)
  have hW:narrowPuzzle hd c n A B=W:=actual_narrow_puzzle_eq_raw_component hd G.hc G.hAB G.hB1 G.hA G.hB G.hAP
  rw [hW] at hz
  obtain ⟨α,β,hMark,hDis,hFr⟩:=actual_raw_boundary_pairs hd G.hc one_pos G.hAB G.hB1 G.landingA G.landingB hReg (narrowSample hd c n A B)
  have hz0:greenPotential d c z=0:=greenPotential_zero_of_mem_filled hd hzK
  rcases hFr hz with h|h
  · have hh:1/(d:ℝ)^n ≤ greenPotential d c z:=h
    rw [hz0] at hh
    have hp:0<1/(d:ℝ)^n:=by positivity
    linarith
  · obtain ⟨x,hx⟩:=mem_iUnion.1 h
    have he (u:ℂ)(hu:‖u‖=1)(hRay:z ∈ ActualMarkedRayCuts.closedRay (ActualRawBoundaryPairs.χ d hd) c u x.val):z=x.val:=by
      rcases hRay with h|⟨t,ht,rfl⟩
      · exact h
      · have hh:=ray_green_any (globalChart d hd) hu (show greenPotential d c 0<t by rw [greenPotential_zero_of_mem hd G.hc];exact ht)
        rw [hh] at hz0;exact ((ne_of_gt (show 0<t from ht)) hz0).elim
    rcases hx with h|h
    · rw [he _ (hMark x).1 h];exact x.2.2
    · rw [he _ (hMark x).2.1 h];exact x.2.2

/-- An actual filled point of closure narrow puzzle whose first
return is not the old boundary mark lies in the open puzzle. -/
theorem actual_narrow_interior_of_nonvertex (G:Gate (n:=n) hd c q A B 1 P V)
    (hReg:q∉criticalValueSet d c n)
    {z:ℂ}(hz:z ∈ closure (narrowPuzzle hd c n A B))(hzK:z ∈ filledJuliaSet d c)
    (hNot:(criticalIter d c)^[n] z ≠ q):z ∈ narrowPuzzle hd c n A B:=by
  by_contra hOut
  have hFr:z ∈ frontier (narrowPuzzle hd c n A B):=⟨hz,fun h =>hOut (interior_subset h)⟩
  exact hNot (actual_narrow_boundary_vertex G hReg hFr hzK)

/-- On the filled set, the inner characteristic sector's closure
differs from the sector itself only at the old landing point. -/
theorem actual_inner_closure_nonmark (G:Gate (n:=n) hd c q A B 1 P V)
    {z:ℂ}(hz:z ∈ closure (sectorBelow hd c A B 1 q))(hzK:z ∈ filledJuliaSet d c)(hne:z ≠ q):
    z ∈ sectorBelow hd c A B 1 q:=by
  let C:=actualClosedRay hd c A q∪actualClosedRay hd c B q
  let U:=connectedComponentIn Cᶜ (physicalStrip hd c (1,(A+B)/2))
  have hLine:=actual_closed_pair_line hd G.hc G.landingA G.landingB
  have hC:IsClosed C:=hLine.1
  have hz0:greenPotential d c z=0:=greenPotential_zero_of_mem_filled hd hzK
  have hzCut:z∉C:=by
    intro h
    have hr (θ:ℝ)(hx:z ∈ actualClosedRay hd c θ q):False:=by
      obtain ⟨t,ht,he⟩:=hx
      by_cases h:t=0
      · subst t;apply hne;simpa [completedRay,extendLanding] using he.symm
      · have hp:0<t:=lt_of_le_of_ne ht (Ne.symm h)
        have he':physicalStrip hd c (t,θ)=z:=by simpa [completedRay,extendLanding,hp] using he
        rw [←he',physicalStrip_green hd G.hc hp] at hz0
        linarith
    rcases h with h|h
    · exact hr A h
    · exact hr B h
  have hzU:z ∈ closure U:=closure_mono inter_subset_left hz
  have hzU':z ∈ U:=by
    obtain ⟨_,hWo,hDis,hAll,_,_⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
    have hBoth:z ∈ U∪connectedComponentIn Cᶜ (physicalStrip hd c (1,(B+A+1)/2)):=by
      rw [hAll];exact hzCut
    rcases hBoth with h|h
    · exact h
    · exact (disjoint_left.1 (hDis.closure_left hWo) hzU h).elim
  exact ⟨hzU',by change greenPotential d c z<1;rw [hz0];norm_num⟩

end GeneralMultibrot.ActualNarrowEndpointCapture
end PartActualNarrowEndpointCapture

section PartActualNarrowWordTrap
/- The genuine dynamical critical prefix associated with an allowed
right-endpoint word is trapped, before its final old mark. Every
earlier state is shown from actual landing rays and regular raw
boundary geometry, not assumed by symbolic coding. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowAllowedDigits
open GeneralMultibrot.ActualNarrowFixedStrips GeneralMultibrot.ActualNarrowWordGap
open GeneralMultibrot.ActualNarrowEndpointCapture GeneralMultibrot.ActualNarrowIteratedCore
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualNarrowWordTrap
set_option maxHeartbeats 2100000

lemma word_right_endpoint_interior {D A B:ℝ}{S:Set ℤ}(hD:0<D)(hAB:A<B)
    {jA jB i:ℤ}(hA:D*A=A+jA)(hB:D*B=B+jB)(hS:S⊆Icc jA jB)
    (hi:i ∈ S)(hin:i<jB)(w:List ℤ)(hw:∀k ∈ w,k ∈ S):
    wordAngle D (w++[i]) B ∈ Ioo A B:=by
  rw [wordAngle_append]
  have hiA:(jA:ℝ) ≤ i:=by exact_mod_cast (hS hi).1
  have hiB:(i:ℝ)<jB:=by exact_mod_cast hin
  apply wordAngle_open_interval hD hA hB hS w hw
  change (B+(i:ℝ))/D∈Ioo A B
  exact ⟨(lt_div_iff₀ hD).2 (by linarith),(div_lt_iff₀ hD).2 (by linarith)⟩

/-- Dynamic image of a literal affine word angle deletes its first
digit, with the actual polynomial return and exact phase turn. -/
theorem actual_word_ray_forward {d n:ℕ}{hd:2 ≤ d}{c z:ℂ}(hc:c ∈ multibrotSet d)
    (i:ℤ)(w:List ℤ)(t:ℝ)
    (h:Tendsto (fun s =>physicalStrip hd c (s,wordAngle ((d:ℝ)^n) (i::w) t)) (𝓝[>]0) (𝓝 z)):
    Tendsto (fun s =>physicalStrip hd c (s,wordAngle ((d:ℝ)^n) w t)) (𝓝[>]0) (𝓝 ((criticalIter d c)^[n] z)):=by
  let D:ℝ:=(d:ℝ)^n
  let θ:=wordAngle D (i::w) t
  have hD:0<D:=by positivity
  have hφ:θ ∈ landingAngles d hd c z:=by
    change Tendsto (rayPt (fun p =>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>]0) (𝓝 z)
    simpa only [physicalStrip_eq_angle_ray] using h
  have hL:=phase_lands_iterate hd hc hφ n
  have hL':Tendsto (fun s =>physicalStrip hd c (s,D*θ)) (𝓝[>]0) (𝓝 ((criticalIter d c)^[n] z)):=by
    simp only [physicalStrip_eq_angle_ray];exact hL
  have hShift:D*θ=wordAngle D w t+i:=by dsimp [θ,wordAngle];field_simp
  rw [hShift] at hL'
  simpa only [physical_turn] using hL'

/-- All earlier return states along the actual dynamic right-endpoint
ray are in the closed narrow puzzle, all strictly earlier than the
final substrip are in its open interior, and every state before the
old mark is on the open characteristic side. -/
theorem actual_word_prefix_trapped {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){jA jB i:ℤ}
    (hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (hi:i ∈ allowedDigits hd c n A B jA jB)(hiB:i<jB)
    (hReg:q∉criticalValueSet d c n)
    (w:List ℤ)(hw:∀k ∈ w,k ∈ allowedDigits hd c n A B jA jB):
    ∀z ∈ filledJuliaSet d c,
      Tendsto (fun s =>physicalStrip hd c (s,wordAngle ((d:ℝ)^n) (w++[i]) B)) (𝓝[>]0) (𝓝 z)→
      (∀j<w.length+1,((criticalIter d c)^[n])^[j] z ≠ q)→
      ∀j<w.length+1,
        ((criticalIter d c)^[n])^[j] z ∈ closure (narrowPuzzle hd c n A B)∧
        (j+1<w.length+1→((criticalIter d c)^[n])^[j] z ∈ narrowPuzzle hd c n A B)∧
        ((criticalIter d c)^[n])^[j] z ∈ sectorBelow hd c A B 1 q:=by
  let D:ℝ:=(d:ℝ)^n
  let S:=allowedDigits hd c n A B jA jB
  let F:= (criticalIter d c)^[n]
  let W:=narrowPuzzle hd c n A B
  let R:=sectorBelow hd c A B 1 q
  have hD:0<D:=by positivity
  have hS:S⊆Icc jA jB:=fun _ h =>h.1
  have hWsub:W⊆R:=by
    rw [show W=narrowPuzzle hd c n A B from rfl,Gate.narrowPuzzle_eq G]
    exact Gate.first_core_in_sector G
  have hF:MapsTo F (filledJuliaSet d c) (filledJuliaSet d c):=by
    have hf:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
      intro z hz
      change z ∈ (criticalIter d c)⁻¹' filledJuliaSet d c
      rwa [preimage_filledJuliaSet hd]
    exact hf.iterate n
  induction w with
  | nil =>
    intro z hzK hzLand hzNe j hj
    have hj0:j=0:=by simpa using hj
    subst j
    have hzLand':Tendsto (fun s =>physicalStrip hd c (s,(B+(i:ℝ))/D)) (𝓝[>]0) (𝓝 z):=hzLand
    have hzC:z ∈ closure W:=actual_closed_selected_landing G hjA hjB hi
      ⟨(div_le_div_iff_of_pos_right hD).2 (by linarith [G.hAB]),le_rfl⟩ hzLand'
    have hzR:z ∈ R:=actual_inner_closure_nonmark G (closure_mono hWsub hzC) hzK (hzNe 0 (by simp))
    exact ⟨hzC,fun h =>False.elim (by simpa using h),hzR⟩
  | cons k w ih =>
    intro z hzK hzLand hzNe j hj
    have hk:=hw k (by simp)
    have hw':∀l ∈ w,l ∈ S:=fun l hl =>hw l (List.mem_cons_of_mem k hl)
    have hTail:wordAngle D (w++[i]) B ∈ Ioo A B:=word_right_endpoint_interior hD G.hAB hjA hjB hS hi hiB w hw'
    have hzLand':Tendsto (fun s =>physicalStrip hd c (s,(wordAngle D (w++[i]) B+(k:ℝ))/D)) (𝓝[>]0) (𝓝 z):=hzLand
    have hzC:z ∈ closure W:=actual_closed_selected_landing G hjA hjB hk
      ⟨(div_le_div_iff_of_pos_right hD).2 (by linarith [hTail.1]),(div_le_div_iff_of_pos_right hD).2 (by linarith [hTail.2])⟩ hzLand'
    have hzI:z ∈ W:=actual_narrow_interior_of_nonvertex G hReg hzC hzK
      (show F z ≠ q from by simpa only [iterate_one] using hzNe 1 (by simp))
    cases j with
    | zero =>exact ⟨hzC,fun _=>hzI,hWsub hzI⟩
    | succ j =>
      rw [show ((criticalIter d c)^[n])^[j+1] z=F^[j] (F z) by exact iterate_succ_apply F j z]
      have hLandF:=actual_word_ray_forward G.hc k (w++[i]) B hzLand
      have hNeF:∀t<w.length+1,F^[t] (F z) ≠ q:=by
        intro t ht
        rw [←iterate_succ_apply]
        exact hzNe (t+1) (by simpa using Nat.succ_lt_succ ht)
      have hj':j<w.length+1:=by simpa using hj
      have h:=ih hw' (F z) (hF hzK) hLandF hNeF j hj'
      exact ⟨h.1,fun hh =>h.2.1 (by simpa using hh),h.2.2⟩

/-- In particular the actual critical value belongs to every
earlier finite iterated core before the new gap's final depth. -/
theorem actual_word_critical_trap {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){jA jB i:ℤ}
    (hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (hi:i ∈ allowedDigits hd c n A B jA jB)(hiB:i<jB)
    (hReg:q∉criticalValueSet d c n)(w:List ℤ)
    (hw:∀k ∈ w,k ∈ allowedDigits hd c n A B jA jB)
    (hLand:Tendsto (fun s =>physicalStrip hd c (s,wordAngle ((d:ℝ)^n) (w++[i]) B)) (𝓝[>]0) (𝓝 c))
    (hNe:∀j<w.length+1,((criticalIter d c)^[n])^[j] c ≠ q):
    ∀j<w.length+1,c ∈ iteratedCore ((criticalIter d c)^[n]) (backwardSource d c n 0 V q) (sectorBelow hd c A B 1 q) j:=by
  have hcK:c ∈ filledJuliaSet d c:=by
    have h0:(0:ℂ) ∈ filledJuliaSet d c:=G.hc
    have hInv:=preimage_filledJuliaSet hd (c:=c)
    have hh:(0:ℂ) ∈ (criticalIter d c)⁻¹' filledJuliaSet d c:=hInv.symm ▸ h0
    simpa [criticalIter,zero_pow (by omega:d ≠ 0)] using hh
  have h:=actual_word_prefix_trapped G hjA hjB hi hiB hReg w hw c hcK hLand hNe
  intro j hj
  apply (iteratedCore_membership _ _ _ j c).2
  refine ⟨?_,(h j hj).2.2⟩
  intro t ht
  have hh:((criticalIter d c)^[n])^[t] c ∈ narrowPuzzle hd c n A B:=(h t (by omega)).2.1 (by omega)
  rw [Gate.narrowPuzzle_eq G] at hh
  exact hh.1

end GeneralMultibrot.ActualNarrowWordTrap
end PartActualNarrowWordTrap

section PartActualNarrowWordMate
/- Genuine dynamic co-landing of the two formal affine word-gap
endpoints, derived from a finite actual critical trap, the exact
iterated physical component, and its true regular old-mark mate. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowAllowedDigits
open GeneralMultibrot.ActualNarrowWordGap GeneralMultibrot.ActualNarrowWordTrap
open GeneralMultibrot.ActualNarrowAngularIteration GeneralMultibrot.ActualNarrowIteratedCore
open GeneralMultibrot.ActualNarrowGapMate GeneralMultibrot.ActualNarrowEndpointCapture
open GeneralMultibrot.ActualNarrowExtremeDigits GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualNarrowWordMate
set_option maxHeartbeats 2700000

/-- A genuine critical ray at the left boundary of a new forbidden
gap forces the mate to be the right boundary of exactly that gap.
The conclusion includes every actual finite-return critical
survivor state, including the fixed eventual old mark. -/
theorem actual_word_gap_dynamic_mate {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){jA jB i j:ℤ}
    (hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (hi:i ∈ allowedDigits hd c n A B jA jB)(hj:j ∈ allowedDigits hd c n A B jA jB)(hij:i<j)
    (hNext:∀k ∈ allowedDigits hd c n A B jA jB,¬(i<k∧k<j))
    (w:List ℤ)(hw:∀k ∈ w,k ∈ allowedDigits hd c n A B jA jB)
    (hReg:q∉criticalValueSet d c (n*(w.length+1)))
    (hL:Tendsto (fun s =>physicalStrip hd c (s,wordAngle ((d:ℝ)^n) (w++[i]) B)) (𝓝[>]0) (𝓝 c))
    (hPow:(phaseAngle (wordAngle ((d:ℝ)^n) (w++[i]) B))^(d^(n*(w.length+1)))=phaseAngle B)
    (hF:(criticalIter d c)^[n*(w.length+1)] c=q)
    (hNe:∀l<w.length+1,((criticalIter d c)^[n])^[l] c ≠ q):
    Tendsto (fun s =>physicalStrip hd c (s,wordAngle ((d:ℝ)^n) (w++[j]) A)) (𝓝[>]0) (𝓝 c) ∧
    ∀l:ℕ,((criticalIter d c)^[n])^[l] c ∈ closure (narrowPuzzle hd c n A B):=by
  let D:ℝ:=(d:ℝ)^n
  let l:=w.length+1
  let m:=n*l
  let S:=allowedDigits hd c n A B jA jB
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let R:=sectorBelow hd c A B 1 q
  let U:=backwardSource d c n 0 V q
  let C:=iteratedCore F U R l
  let T:=angularCore D A B S l
  let α:=wordAngle D (w++[i]) B
  let β:=wordAngle D (w++[j]) A
  have hD:0<D:=by positivity
  have hS:S⊆Icc jA jB:=fun _ h =>h.1
  have hiB:i<jB:=hij.trans_le hj.1.2
  have hjA':jA<j:=hi.1.1.trans_lt hij
  have hReg1:q∉criticalValueSet d c n:=by
    apply not_mem_criticalValueSet_iff.2
    intro k hk hkn
    exact not_mem_criticalValueSet_iff.1 hReg k hk (hkn.trans (by change n ≤ n*(w.length+1);nlinarith))
  have hTrap:=actual_word_critical_trap G hjA hjB hi hiB hReg1 w hw hL hNe
  have hAdj:=actual_word_gap_adjacent_samples (D:=D) (A:=A) (B:=B) hD G.hAB w hw hi hj
  have hGap:=actual_word_new_gap_disjoint hD G.hAB G.hB1 hjA hjB hS hi hj hij hNext w hw
  have hαβ0:=sibling_bounds hD G.hAB G.hB1 hjA hjB hS hi hj hij
  have hαβ:α<β:=by
    dsimp [α,β]
    rw [wordAngle_append,wordAngle_append]
    exact wordAngle_increasing hD w hαβ0.2.1
  have hα:α ∈ Ioo A B:=word_right_endpoint_interior hD G.hAB hjA hjB hS hi hiB w hw
  have hβ:β ∈ Ioo A B:=by
    dsimp [β];rw [wordAngle_append]
    exact wordAngle_open_interval hD hjA hjB hS w hw ⟨hαβ0.1.trans hαβ0.2.1,hαβ0.2.2⟩
  have hAng:T⊆Ioo A B:=angularCore_subset hD hjA hjB hS l
  have hC:{s θ:ℝ}→s ∈ Ioo 0 (1/D^l)→θ ∈ Ioo A B→
    (physicalStrip hd c (s,θ) ∈ C↔θ ∈ T):=fun hs hθ=>actual_iterated_angular_core G hjA hjB l hs hθ
  obtain ⟨v,hv,hvT⟩:=hAdj.1 1 one_pos
  let s:=1/(2*D^l)
  have hs:s ∈ Ioo 0 (1/D^l):=by
    refine ⟨by positivity,?_⟩
    have hPos:0<D^l:=pow_pos hD _
    dsimp [s]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let a:=physicalStrip hd c (s,v)
  have ha:a ∈ C:=(hC hs (hAng hvT)).2 hvT
  have hComp:C=connectedComponentIn (((criticalIter d c)^[m])⁻¹' R) a:=
    Gate.iteratedCore_component G l hTrap l le_rfl a ha
  have hCloseAngle:α ∈ closure T:=by
    rw [mem_closure_iff_nhds]
    intro V' hV'
    obtain ⟨ε,hε,hSub⟩:=Metric.mem_nhds_iff.1 hV'
    obtain ⟨θ,hθ,hθT⟩:=hAdj.1 ε hε
    have hDist:dist θ α<ε:=by rw [Real.dist_eq,abs_of_neg (by linarith [hθ.2])];linarith [hθ.1]
    exact ⟨θ,hSub hDist,hθT⟩
  have hCloseRay(t:ℝ)(ht:t ∈ Ioo 0 (1/D^l)):physicalStrip hd c (t,α) ∈ closure C:=by
    have hInto:(fun θ=>physicalStrip hd c (t,θ)) '' T⊆C:=by
      rintro _ ⟨θ,hθ,rfl⟩
      exact (hC ht (hAng hθ)).2 hθ
    have hCont:Continuous (fun θ:ℝ =>physicalStrip hd c (t,θ)):=by
      apply ContinuousOn.comp_continuous (continuousOn_physicalStrip hd G.hc) (continuous_const.prodMk continuous_id)
      intro θ;exact ht.1
    exact closure_mono hInto (mem_closure_image hCont.continuousAt hCloseAngle)
  have hClose:c ∈ closure C:=by
    apply isClosed_closure.mem_of_tendsto hL
    filter_upwards [Ioo_mem_nhdsGT (show 0<1/D^l by positivity)] with t ht
    exact hCloseRay t ht
  have hDM:(d:ℝ)^m=D^l:=by dsimp [m,D];rw [pow_mul]
  have hLSamp:∀ε>0,∃t ∈ Ioo 0 (1/(d:ℝ)^m),∃θ ∈ Ioo (α-ε) α,
      physicalStrip hd c (t,θ) ∈ C:=by
    intro ε hε
    obtain ⟨θ,hθ,hT⟩:=hAdj.1 ε hε
    refine ⟨s,?_,θ,hθ,(hC hs (hAng hT)).2 hT⟩
    rwa [hDM]
  rw [hComp] at hClose hLSamp
  obtain ⟨b,hbα,hb1,hbPow,hbLand,hDis,hRight⟩:=actual_right_gap_mate hd G.hc G.hAB G.hB1 one_pos
    G.landingA G.landingB hReg hL hPow hF hClose hLSamp
  rw [←hComp] at hDis hRight
  have hbβ:b=β:=by
    rcases lt_trichotomy b β with h|h|h
    · have hwidth:0<(B-A)/(d:ℝ)^m:=div_pos (sub_pos.mpr G.hAB) (by positivity)
      let e:=min (β-b) ((B-A)/(d:ℝ)^m)/2
      have he:0<e:=half_pos (lt_min (sub_pos.mpr h) hwidth)
      have heB:e<β-b:=(half_lt_self (lt_min (sub_pos.mpr h) hwidth)).trans_le (min_le_left _ _)
      have heW:e<(B-A)/(d:ℝ)^m:=(half_lt_self (lt_min (sub_pos.mpr h) hwidth)).trans_le (min_le_right _ _)
      let v:=b+e
      have hv:v ∈ Ioo α β:=⟨by dsimp [v];linarith,by dsimp [v];linarith⟩
      have hvAB:v ∈ Ioo A B:=⟨hα.1.trans hv.1,hv.2.trans hβ.2⟩
      have hsM:s ∈ Ioo 0 (1/(d:ℝ)^m):=by rwa [hDM]
      have hVC:physicalStrip hd c (s,v) ∈ C:=hRight ⟨(s,v),⟨hsM,⟨by dsimp [v];linarith,by dsimp [v];linarith⟩⟩,rfl⟩
      exact (disjoint_left.1 hGap hv ((hC hs hvAB).1 hVC)).elim
    · exact h
    · obtain ⟨v,hv,hT⟩:=hAdj.2 (b-β) (by linarith)
      have hvGap:v ∈ Ioo α b:=⟨hαβ.trans hv.1,by linarith [hv.2]⟩
      have hVC:physicalStrip hd c (s,v) ∈ C:=(hC hs (hAng hT)).2 hT
      exact (disjoint_left.1 hDis ⟨(s,v),⟨hs.1,hvGap⟩,rfl⟩ hVC).elim
  have hMate:Tendsto (fun s =>physicalStrip hd c (s,β)) (𝓝[>]0) (𝓝 c):=hbβ ▸ hbLand
  refine ⟨hMate,?_⟩
  have hPre:=actual_word_prefix_trapped G hjA hjB hi hiB hReg1 w hw c
    (by
      have h0:(0:ℂ) ∈ filledJuliaSet d c:=G.hc
      have hh:(0:ℂ) ∈ (criticalIter d c)⁻¹' filledJuliaSet d c:=(preimage_filledJuliaSet hd (c:=c)).symm ▸ h0
      simpa [criticalIter,zero_pow (by omega:d ≠ 0)] using hh) hL hNe
  obtain ⟨_,hFirst,_⟩:=actual_extreme_digits_selected G hjA hjB
  have hAeq:(A+(jA:ℝ))/D=A:=by apply (div_eq_iff hD.ne').2;linarith
  have hAupper:A ≤ (B+(jA:ℝ))/D:=(le_div_iff₀ hD).2 (by linarith [G.hAB])
  have hqClose:q ∈ closure (narrowPuzzle hd c n A B):=
    actual_closed_selected_landing G hjA hjB hFirst ⟨by rw [hAeq],hAupper⟩ G.landingA
  intro k
  by_cases hk:k<l
  · exact (hPre k hk).1
  · have hkL:l ≤ k:=by omega
    have hFl:F^[l] c=q:=by rw [show F^[l]=(criticalIter d c)^[m] from (iterate_mul (criticalIter d c) n l).symm];exact hF
    have hFq:F q=q:=G.hFix
    have hFix:F^[k-l] q=q:=iterate_fixed hFq _
    have hEq:F^[k] c=q:=by
      rw [show k=(k-l)+l by omega,iterate_add_apply,hFl,hFix]
    exact hEq.symm ▸ hqClose

end GeneralMultibrot.ActualNarrowWordMate
end PartActualNarrowWordMate

section PartActualNarrowWordPreperiod
/- Exact absolute preperiod of new finite affine-word endpoints.
The last nonextreme physical inverse label survives every prefix
by the verified integer residue lemma. -/
open Set Filter Topology
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGapPreperiod GeneralMultibrot.ActualNarrowWordGap
open GeneralMultibrot.ActualNarrowAllowedDigits GeneralMultibrot.ActualNarrowGateCore
open GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualNarrowWordPreperiod
set_option maxHeartbeats 1300000

/-- Prefixing a finite selected word produces an exact integer lift
label, with the correct total absolute exponent. -/
lemma actual_word_integer_lift {d n:ℕ}(hd:2 ≤ d)(w:List ℤ)(t:ℝ):
    ∃J:ℤ,(d:ℝ)^(n*w.length)*wordAngle ((d:ℝ)^n) w t=t+J:=by
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D:=by positivity
  induction w with
  | nil =>exact ⟨0,by simp [wordAngle]⟩
  | cons a w ih =>
    obtain ⟨J,hJ⟩:=ih
    refine ⟨J+((d:ℤ)^n)^w.length*a,?_⟩
    have hJ':D^w.length*wordAngle D w t=t+J:=by simpa [D,pow_mul] using hJ
    rw [List.length_cons,pow_mul,pow_succ]
    change (D^w.length*D)*((wordAngle D w t+a)/D)=_
    push_cast
    change (D^w.length*D)*((wordAngle D w t+a)/D)=t+((J:ℝ)+D^w.length*a)
    field_simp
    nlinarith [hJ']

/-- Nonextreme last digit yields exact absolute preperiod after
any finite prefix. Its phase after that preperiod is exactly the
designated periodic endpoint. -/
theorem actual_word_endpoint_exact_preperiod {d n:ℕ}(hd:2 ≤ d)(hn:0<n)
    {b:ℝ}{i K:ℤ}(hb:((d:ℝ)^n-1)*b=K)
    (hneq:¬(d:ℤ)∣i-K)(w:List ℤ):
    let m:=n*(w.length+1)
    let θ:=wordAngle ((d:ℝ)^n) (w++[i]) b
    (phaseAngle θ)^(d^m)=phaseAngle b∧
    (phaseAngle b)^(d^n)=phaseAngle b∧
    ∀j:ℕ,j<m→∀s:ℕ,0<s→((phaseAngle θ)^(d^j))^(d^s) ≠ (phaseAngle θ)^(d^j):=by
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D:=by positivity
  have hAux:∀w:List ℤ,∃J:ℤ,(d:ℝ)^(n*(w.length+1))*wordAngle D (w++[i]) b=b+J∧¬(d:ℤ)∣J-K:=by
    intro w
    induction w with
    | nil =>
      refine ⟨i,?_,hneq⟩
      simp only [List.length_nil,Nat.zero_add,Nat.mul_one,List.nil_append,wordAngle]
      change D*((b+(i:ℝ))/D)=b+i
      field_simp
    | cons a w ih =>
      obtain ⟨J,hJ,hNot⟩:=ih
      let P:ℤ:=((d:ℤ)^n)^w.length*a
      refine ⟨J+(d:ℤ)^n*P,?_,prefix_preserves_gap_digit (P:=P) hn hNot⟩
      have hJ':D^(w.length+1)*wordAngle D (w++[i]) b=b+J:=by simpa [D,pow_mul] using hJ
      rw [List.length_cons,List.cons_append,pow_mul,pow_succ]
      change (D^(w.length+1)*D)*((wordAngle D (w++[i]) b+a)/D)=_
      push_cast
      change (D^(w.length+1)*D)*((wordAngle D (w++[i]) b+a)/D)=b+((J:ℝ)+D*(P:ℝ))
      have hP:(P:ℝ)=D^w.length*(a:ℝ):=by simp [P,D]
      rw [hP]
      rw [show D^(w.length+1)=D^w.length*D by rw [pow_succ]] at hJ' ⊢
      field_simp
      nlinarith [hJ']
  obtain ⟨J,hJ,hNot⟩:=hAux w
  exact exact_gap_endpoint_preperiod hd hn (Nat.mul_pos hn (by omega)) hb hJ hNot

/-- At every actual inner gap, both affine endpoints have the
same exact absolute terminal-block depth, derived from genuine
last-digit distinctness of physically selected strips. -/
theorem actual_new_gap_exact_preperiod {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){jA jB i j:ℤ}
    (hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (hi:i ∈ allowedDigits hd c n A B jA jB)(hj:j ∈ allowedDigits hd c n A B jA jB)
    (hiA:jA ∈ allowedDigits hd c n A B jA jB)(hiB:jB ∈ allowedDigits hd c n A B jA jB)
    (hij:i<j)(w:List ℤ):
    let m:=n*(w.length+1)
    let α:=wordAngle ((d:ℝ)^n) (w++[i]) B
    let β:=wordAngle ((d:ℝ)^n) (w++[j]) A
    (phaseAngle α)^(d^m)=phaseAngle B∧(phaseAngle β)^(d^m)=phaseAngle A∧
    (∀k:ℕ,k<m→∀s:ℕ,0<s→((phaseAngle α)^(d^k))^(d^s) ≠ (phaseAngle α)^(d^k))∧
    (∀k:ℕ,k<m→∀s:ℕ,0<s→((phaseAngle β)^(d^k))^(d^s) ≠ (phaseAngle β)^(d^k)):=by
  have hRight:¬(d:ℤ)∣i-jB:=by
    intro h
    have hEq:=actual_allowed_last_digit_inj G hjA hjB hiB hi h
    exact (ne_of_lt (hij.trans_le hj.1.2)) hEq.symm
  have hLeft:¬(d:ℤ)∣j-jA:=by
    intro h
    have hEq:=actual_allowed_last_digit_inj G hjA hjB hiA hj h
    exact (ne_of_lt (hi.1.1.trans_lt hij)) hEq
  have hb:((d:ℝ)^n-1)*B=jB:=by nlinarith
  have ha:((d:ℝ)^n-1)*A=jA:=by nlinarith
  obtain ⟨hα,_,hαN⟩:=actual_word_endpoint_exact_preperiod hd G.hn hb hRight w
  obtain ⟨hβ,_,hβN⟩:=actual_word_endpoint_exact_preperiod hd G.hn ha hLeft w
  exact ⟨hα,hβ,hαN,hβN⟩

end GeneralMultibrot.ActualNarrowWordPreperiod
end PartActualNarrowWordPreperiod

section PartActualStrictEventualParameter
/- Strictly preperiodic actual parameter phase has postcritically
finite landing and cannot land at any parabolic parameter. This
is needed at genuine finite gap endpoints. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.StrictPreperiodicParabolicExclusion GeneralMultibrot.PostcriticalPhaseCorrespondence
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualStrictEventualParameter
set_option maxHeartbeats 1700000

/-- Any actual parameter landing at a parabolic parameter has
periodic phase, whenever phase is eventually periodic. -/
theorem actual_eventual_parameter_cannot_land_parabolic {d m n:ℕ}(hd:2 ≤ d)(hn:0<n)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {u c:ℂ}(hu:‖u‖=1)(hphase:(u^(d^m))^(d^n)=u^(d^m))
    (hStrict:∀k:ℕ,0<k→u^(d^k) ≠ u)
    (hc:c ∈ multibrotSet d)(hRay:Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>]0) (𝓝 c)):
    ¬∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d c b N=b∧cycleMultiplier d c b N=1:=by
  rintro ⟨N,hN,b,hFix,hPar⟩
  have hcl:c ∈ closure (phaseParameters d (fun p =>globalPhi d hd p.1 p.2) u):=by
    apply mem_closure_of_tendsto hRay
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_parameter_ray_in_phase hd E hE hu ht
  have hex:∃j:ℕ,0<j∧u^(d^(m+j))=u^(d^m):=by
    refine ⟨n,hn,?_⟩
    rw [pow_add,pow_mul,hphase]
  let j:=Nat.find hex
  have hj:=Nat.find_spec hex
  have hjmin:∀k:ℕ,0<k→k<j→u^(d^(m+k)) ≠ u^(d^m):=by
    intro k hk hkj hEq
    exact (not_le_of_gt hkj) (Nat.find_min' hex ⟨hk,hEq⟩)
  exact hStrict j hj.1 (actual_parabolic_cluster_phase_is_periodic hd (globalChart d hd) hc hu hcl hN hFix hPar hj.1 hj.2 hjmin)

/-- A strictly preperiodic phase's actual parameter ray has actual
PCF landing and the same true dynamical critical-value ray. -/
theorem actual_strict_eventual_landing_pcf {d m n:ℕ}(hd:2 ≤ d)(hn:0<n)
    {u:ℂ}(hu:‖u‖=1)(hphase:(u^(d^m))^(d^n)=u^(d^m))
    (hStrict:∀k:ℕ,0<k→u^(d^k) ≠ u):
    ∃c:ℂ,c ∈ multibrotSet d∧
      (∃k l:ℕ,k<l∧orbitPoint d c c k=orbitPoint d c c l)∧
      Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) u) (𝓝[>]0) (𝓝 c)∧
      Tendsto (DynamicalRays.rayPt (fun p =>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 c)∧
      ¬∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d c b N=b∧cycleMultiplier d c b N=1:=by
  let E:=canonicalExteriorData d hd
  obtain ⟨c,hc,hAlt,hLand⟩:=eventual_parameter_ray_lands hd E (canonicalExteriorData_eq d hd) hu hn hphase
  have hNoPar:=actual_eventual_parameter_cannot_land_parabolic hd hn E (canonicalExteriorData_eq d hd) hu hphase hStrict hc hLand
  have hPcf:∃k l:ℕ,k<l∧orbitPoint d c c k=orbitPoint d c c l:=by
    rcases hAlt with h|h
    · obtain ⟨q,hq,hμ⟩:=h
      exact (hNoPar ⟨n,hn,q,hq.2,hμ⟩).elim
    · refine ⟨m,m+n,by omega,?_⟩
      have hEq(k:ℕ):criticalOrbit d c (k+1)=orbitPoint d c c k:=by
        change orbitPoint d c 0 (k+1)=_
        rw [orbitPoint_add,orbitPoint_succ,orbitPoint_zero,zero_pow (by omega:d ≠ 0),zero_add]
      rw [←hEq,←hEq,show m+n+1=m+1+n by omega]
      exact h.symm
  exact ⟨c,hc,hPcf,hLand,(postcritical_phase_correspondence hd hn hc hu hphase hPcf).1 hLand,hNoPar⟩

lemma parameterStrip_lands_of_phase {d:ℕ}(hd:2 ≤ d)(E:ExteriorData d){θ:ℝ}{r:ℂ}
    (h:Tendsto (ParameterRaysCore.rayPt E (phaseAngle θ)) (𝓝[>]0) (𝓝 r)):
    Tendsto (fun t =>parameterStrip E (t,θ)) (𝓝[>]0) (𝓝 r):=by
  have hd0:0<(d:ℝ):=by positivity
  have hScale:Tendsto (fun t:ℝ =>t/(d:ℝ)) (𝓝[>]0) (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · simpa using ((continuous_id.div_const (d:ℝ)).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hd0
  apply (h.comp hScale).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply,parameterStrip_as_ray hd E,strip_zero_phaseAngle]

/-- A true phase inside the physical old angular sector lands in
the actual open wake, unless it is exactly the old root. -/
theorem actual_parameter_landing_in_open_wake {d:ℕ}(hd:2 ≤ d)(E:ExteriorData d)
    {A B θ:ℝ}{r c:ℂ}(hAB:A<B)(hB1:B<A+1)(hθ:θ ∈ Ioo A B)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (hL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle θ)) (𝓝[>]0) (𝓝 c))
    (hc:c ∈ multibrotSet d)(hne:c ≠ r):
    c ∈ Wake E A B r (parameterStrip E (1,(A+B)/2)):=by
  let G:=Cut E A B r
  let U:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  let W:=Wake E A B r (parameterStrip E (1,(B+A+1)/2))
  obtain ⟨_,hWo,hDis,hAll,hLeft,_⟩:=parameter_ray_pair_two_components hd E hAB hB1
    (parameterStrip_lands_of_phase hd E hA) (parameterStrip_lands_of_phase hd E hB)
  have hC:c ∈ closure U:=by
    apply isClosed_closure.mem_of_tendsto (parameterStrip_lands_of_phase hd E hL)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact subset_closure (hLeft ⟨(t,θ),⟨ht,hθ⟩,rfl⟩)
  have hLine:CutTopology.Line (multibrotSet d) G r:=by
    unfold G Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hA hB
  have hcG:c∉G:=by
    intro h
    have he:c ∈ multibrotSet d∩G:=⟨hc,h⟩
    rw [hLine.2] at he
    exact hne he
  have hBoth:c ∈ U∪W:=by
    have hEq:U∪W=Gᶜ:=hAll
    rw [hEq];exact hcG
  rcases hBoth with h|h
  · exact h
  · exact (disjoint_left.1 (hDis.closure_left hWo) hC h).elim

end GeneralMultibrot.ActualStrictEventualParameter
end PartActualStrictEventualParameter

section PartActualNarrowParameterGap
/- Actual parameter ray pair of every finite newly omitted digit
gap. The parameter landing is derived by exact preperiod, actual
postcritical correspondence, and genuine dynamic co-landing.
The landing belongs to the actual closed narrow-copy survivor
set, not a symbolic little-copy proxy. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowWordMate GeneralMultibrot.ActualNarrowWordPreperiod
open GeneralMultibrot.ActualStrictEventualParameter GeneralMultibrot.ActualNarrowAllowedDigits
open GeneralMultibrot.ActualNarrowExtremeDigits GeneralMultibrot.ActualNarrowWordGap
open GeneralMultibrot.ActualNarrowWordTrap
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.PostcriticalPhaseCorrespondence
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualNarrowParameterGap
set_option maxHeartbeats 3000000

/-- The actual canonical normalized exterior rays of every finite
new inner gap both land at the same actual narrow-copy parameter. -/
theorem actual_new_word_gap_parameter_pair {d n:ℕ}(hd:2 ≤ d)
    {r c₀ q₀:ℂ}{A B:ℝ}{P₀ V₀:Set ℂ}
    (G₀:Gate (n:=n) hd c₀ q₀ A B 1 P₀ V₀)
    (hRoot:∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d r b N=b∧cycleMultiplier d r b N=1)
    (hRA:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hRB:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (hPortrait:∀c ∈ multibrotSet d,c ∈ Wake (canonicalExteriorData d hd) A B r
      (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2))→
      ∃q:ℂ,∃P V:Set ℂ,Gate (n:=n) hd c q A B 1 P V∧1<‖cycleMultiplier d c q n‖)
    {jA jB i j:ℤ}(hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (hi:i ∈ allowedDigits hd c₀ n A B jA jB)(hj:j ∈ allowedDigits hd c₀ n A B jA jB)(hij:i<j)
    (hNext:∀k ∈ allowedDigits hd c₀ n A B jA jB,¬(i<k∧k<j))
    (w:List ℤ)(hw:∀k ∈ w,k ∈ allowedDigits hd c₀ n A B jA jB):
    let α:=wordAngle ((d:ℝ)^n) (w++[i]) B
    let β:=wordAngle ((d:ℝ)^n) (w++[j]) A
    ∃c ∈ actualNarrowCopy hd (canonicalExteriorData d hd) n A B r,
      Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle α)) (𝓝[>]0) (𝓝 c)∧
      Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle β)) (𝓝[>]0) (𝓝 c):=by
  let E:=canonicalExteriorData d hd
  let D:ℝ:=(d:ℝ)^n
  let S:=allowedDigits hd c₀ n A B jA jB
  let l:=w.length+1
  let m:=n*l
  let α:=wordAngle D (w++[i]) B
  let β:=wordAngle D (w++[j]) A
  have hD:0<D:=by positivity
  have hm:0<m:=Nat.mul_pos G₀.hn (by omega)
  have hS:S⊆Icc jA jB:=fun _ h =>h.1
  have hα:α ∈ Ioo A B:=word_right_endpoint_interior hD G₀.hAB hjA hjB hS hi (hij.trans_le hj.1.2) w hw
  obtain ⟨_,hFirst,hLast⟩:=actual_extreme_digits_selected G₀ hjA hjB
  obtain ⟨hαPow,hβPow,hαExact,hβExact⟩:=actual_new_gap_exact_preperiod G₀ hjA hjB hi hj hFirst hLast hij w
  have hBP:(phaseAngle B)^(d^n)=phaseAngle B:=by
    rw [←phaseAngle_pow]
    exact (ActualCoLandingPeriod.phaseAngle_eq_iff).2 ⟨jB,by exact_mod_cast hjB⟩
  have hPhase:(((phaseAngle α)^(d^m))^(d^n))=(phaseAngle α)^(d^m):=by rw [hαPow,hBP]
  have hStrict:∀k:ℕ,0<k→(phaseAngle α)^(d^k) ≠ phaseAngle α:=by
    intro k hk
    simpa only [pow_zero,pow_one] using hαExact 0 hm k hk
  obtain ⟨c,hc,hPCF,hLand,hLandD,hNoPar⟩:=actual_strict_eventual_landing_pcf hd G₀.hn (norm_phaseAngle α) hPhase hStrict
  have hcne:c ≠ r:=fun h =>hNoPar (h.symm ▸ hRoot)
  have hcW:c ∈ Wake E A B r (parameterStrip E (1,(A+B)/2)):=
    actual_parameter_landing_in_open_wake hd E G₀.hAB G₀.hB1 hα hRA hRB hLand hc hcne
  obtain ⟨q,P,V,G,hRep⟩:=hPortrait c hc hcW
  have hDigits:=allowed_digits_same G₀ G jA jB
  have hi':i ∈ allowedDigits hd c n A B jA jB:=hDigits ▸ hi
  have hj':j ∈ allowedDigits hd c n A B jA jB:=hDigits ▸ hj
  have hNext':∀k ∈ allowedDigits hd c n A B jA jB,¬(i<k∧k<j):=fun k hk =>hNext k (hDigits.symm ▸ hk)
  have hw':∀k ∈ w,k ∈ allowedDigits hd c n A B jA jB:=fun k hk =>hDigits ▸ hw k hk
  have hDL:Tendsto (fun s =>physicalStrip hd c (s,α)) (𝓝[>]0) (𝓝 c):=by
    simpa only [physicalStrip_eq_angle_ray] using hLandD
  have hDL':α ∈ landingAngles d hd c c:=hLandD
  have hF:(criticalIter d c)^[m] c=q:=by
    have hIm:=phase_lands_iterate hd hc hDL' m
    have hIm':Tendsto (DynamicalRays.rayPt (fun p =>globalChi d hd p.1 p.2) c (phaseAngle ((d:ℝ)^m*α))) (𝓝[>]0)
        (𝓝 ((criticalIter d c)^[m] c)):=hIm
    rw [show phaseAngle ((d:ℝ)^m*α)=phaseAngle B by rw [←Nat.cast_pow,phaseAngle_pow];exact hαPow] at hIm'
    have hB':Tendsto (DynamicalRays.rayPt (fun p =>globalChi d hd p.1 p.2) c (phaseAngle B)) (𝓝[>]0) (𝓝 q):=G.hB
    exact tendsto_nhds_unique hIm' hB'
  have hNoEarly:∀k<m,(criticalIter d c)^[k] c ≠ q:=by
    intro k hk he
    let u:ℂ:=(phaseAngle α)^(d^k)
    have hu:‖u‖=1:=by simp [u,norm_phaseAngle]
    have hIm:=phase_lands_iterate hd hc hDL' k
    have hIm':Tendsto (DynamicalRays.rayPt (fun p =>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 q):=by
      change Tendsto (DynamicalRays.rayPt (fun p =>globalChi d hd p.1 p.2) c (phaseAngle ((d:ℝ)^k*α))) (𝓝[>]0)
        (𝓝 (orbitPoint d c c k)) at hIm
      rw [show phaseAngle ((d:ℝ)^k*α)=u by unfold u;rw [←Nat.cast_pow,phaseAngle_pow],show orbitPoint d c c k=q from he] at hIm
      exact hIm
    have hE:u^(d^(m-k))=phaseAngle B:=by
      unfold u
      rw [←pow_mul,←pow_add,Nat.add_sub_cancel' hk.le]
      exact hαPow
    have hUPer:(u^(d^(m-k)))^(d^n)=u^(d^(m-k)):=by rw [hE,hBP]
    have hμ:cycleMultiplier d c q n ≠ 0:=by
      intro h;rw [h,norm_zero] at hRep;linarith
    have hPer:=periodic_landing_eventual_phase_is_periodic hd G.hn G.hn (globalChart d hd) hc hu G.hFix hμ hIm' hUPer
    exact hαExact k hk (n*n) (Nat.mul_pos G.hn G.hn) hPer
  have hReg:q∉criticalValueSet d c m:=by
    apply not_mem_criticalValueSet_iff.2
    intro k hk hkm he
    have hEq:criticalOrbit d c k=(criticalIter d c)^[k-1] c:=by
      change (criticalIter d c)^[k] 0=_
      conv_lhs => rw [show k=(k-1)+1 by omega,iterate_succ_apply,criticalIter_zero (by omega:0<d)]
    exact hNoEarly (k-1) (by omega) (hEq.symm.trans he.symm)
  have hNe:∀k<l,((criticalIter d c)^[n])^[k] c ≠ q:=by
    intro k hk
    rw [←iterate_mul]
    exact hNoEarly (n*k) (Nat.mul_lt_mul_of_pos_left hk G.hn)
  obtain ⟨hMate,hRec⟩:=actual_word_gap_dynamic_mate G hjA hjB hi' hj' hij hNext' w hw' hReg hDL hαPow hF hNe
  have hBPhase:(((phaseAngle β)^(d^m))^(d^n))=(phaseAngle β)^(d^m):=by rw [hβPow,G.hAP]
  have hMateP:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 c):=
    (postcritical_phase_correspondence hd G.hn hc (norm_phaseAngle β) hBPhase hPCF).2
      (by simpa only [physicalStrip_eq_angle_ray] using hMate)
  refine ⟨c,⟨hc,Or.inr ⟨hcW,?_⟩⟩,hLand,hMateP⟩
  intro k
  have hEq:criticalOrbit d c (n*k+1)=((criticalIter d c)^[n])^[k] c:=by
    change (criticalIter d c)^[n*k+1] 0=_
    rw [iterate_succ_apply,criticalIter_zero (by omega:0<d),iterate_mul]
  rw [hEq];exact hRec k

end GeneralMultibrot.ActualNarrowParameterGap
end PartActualNarrowParameterGap

section PartActualLandingLiftSurjective
/- All actual preimages of a landed ray vertex are reached by at
least one true lifted ray, including critical preimages. No global
regularity of the marked fiber is needed. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.RayPullbackLanding GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualLandingLiftSurjective
set_option maxHeartbeats 2000000

/-- Every point of the actual polynomial fiber receives an actual
lifted external ray of every landed target phase. The proof uses
finite genuine ray tails and openness of the actual polynomial;
it works across arbitrary finite critical multiplicity. -/
theorem actual_landing_lift_surjective {d m:ℕ}(hd:2 ≤ d){c q x u:ℂ}
    (hc:c ∈ multibrotSet d)(hu:‖u‖=1)
    (hU:Tendsto (rayPt (fun p =>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 q))
    (hx:(criticalIter d c)^[m] x=q):
    ∃v:ℂ,‖v‖=1∧v^(d^m)=u∧Tendsto (rayPt (fun p =>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 x):=by
  let E:={v:ℂ//v^(d^m)=u}
  let χ:=fun p:ℂ × ℂ =>globalChi d hd p.1 p.2
  let F:= (criticalIter d c)^[m]
  have hD:0<(d:ℝ)^m:=by positivity
  have hdN:0<d^m:=pow_pos (by omega) _
  have hu0:u ≠ 0:=by intro h;rw [h,norm_zero] at hu;norm_num at hu
  have hE:Finite E:=Nat.finite_of_card_ne_zero (by
    change Nat.card {v:ℂ//v^(d^m)=u} ≠ 0
    rw [powerFiber_natCard (d^m) hdN u hu0];omega)
  letI:Finite E:=hE
  have hV(v:E):‖(v:ℂ)‖=1:=by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num:(0:ℝ) ≤ 1) hdN.ne').1
    rw [←norm_pow,v.2,hu,one_pow]
  choose z hz hzJ hzLand using fun v:E =>ray_landing_pullback_iterate hd (globalChart d hd) hc (hV v) m
    (show Tendsto (rayPt χ c ((v:ℂ)^(d^m))) (𝓝[>]0) (𝓝 q) by simpa only [v.2] using hU)
  by_contra! hNone
  have hNot:∀v:E,z v ≠ x:=by
    intro v he
    exact hNone v.val (hV v) v.2 (he ▸ hzLand v)
  have hFinite:(range z).Finite:=finite_range z
  have hxOut:x ∈ (range z)ᶜ:=by rintro ⟨v,hv⟩;exact hNot v hv
  obtain ⟨ε,hε,hεSub⟩:=Metric.mem_nhds_iff.1 (hFinite.isClosed.isOpen_compl.mem_nhds hxOut)
  let r:=ε/2
  have hr:0<r:=half_pos hε
  have hBall:closedBall x r⊆(range z)ᶜ:=(closedBall_subset_ball (by dsimp [r];linarith)).trans hεSub
  have hAvoid(v:E):∀ᶠ t:ℝ in 𝓝[>]0,rayPt χ c (v:ℂ) t ∈ (closedBall x r)ᶜ:=by
    have hOut:z v∉closedBall x r:=fun h =>hBall h (mem_range_self v)
    exact (hzLand v).eventually (isClosed_closedBall.isOpen_compl.mem_nhds hOut)
  have hAll:∀ᶠ t:ℝ in 𝓝[>]0,∀v:E,rayPt χ c (v:ℂ) t ∈ (closedBall x r)ᶜ:=by
    have hFin:(univ:Set E).Finite:=Set.toFinite _
    exact (eventually_all_finite hFin).2 (fun v hv =>hAvoid v) |>.mono (fun t h v =>h v (mem_univ v))
  obtain ⟨δ,hδ,hδTail⟩:=mem_nhdsGT_iff_exists_Ioc_subset.1 hAll
  have hOpen:IsOpen (F '' ball x r):=iterate_isOpenMap hd c m _ isOpen_ball
  have hq:q ∈ F '' ball x r:=⟨x,mem_ball_self hr,hx⟩
  have hNear:=hU.eventually (hOpen.mem_nhds hq)
  have hTiny:∀ᶠ t:ℝ in 𝓝[>]0,t ∈ Ioo 0 ((d:ℝ)^m*δ):=Ioo_mem_nhdsGT (mul_pos hD hδ)
  obtain ⟨t,ht,htNear⟩:=(hTiny.and hNear).exists
  obtain ⟨y,hy,hyF⟩:=htNear
  have ht0:greenPotential d c 0<t:=by rw [greenPotential_zero_of_mem hd hc];exact ht.1
  have hGreenF:greenPotential d c (F y)=t:=by rw [hyF];exact ray_green_any (globalChart d hd) hu ht0
  change greenPotential d c ((criticalIter d c)^[m] y)=t at hGreenF
  rw [greenPotential_iterate d hd] at hGreenF
  have hPos:0<(d:ℝ)^m*greenPotential d c y:=by rw [hGreenF];exact ht.1
  have hyG:0<greenPotential d c y:=pos_of_mul_pos_right hPos hD.le
  obtain ⟨p,hp,hpg,hpy⟩:=physicalStrip_onto hd hc hyG
  have hpD:(d:ℝ)^m*p.1=t:=by rw [hpg];exact hGreenF
  have hpδ:p.1 ≤ δ:=by
    have hlt:(d:ℝ)^m*p.1<(d:ℝ)^m*δ:=by rw [hpD];exact ht.2
    exact (lt_of_mul_lt_mul_left hlt hD.le).le
  have hMap:(criticalIter d c)^[m] (physicalStrip hd c p)=physicalStrip hd c ((d:ℝ)^m*p.1,(d:ℝ)^m*p.2):=
    physicalStrip_iterate hd hc hp m
  have hEq:physicalStrip hd c (t,(d:ℝ)^m*p.2)=rayPt χ c u t:=by
    calc _=physicalStrip hd c ((d:ℝ)^m*p.1,(d:ℝ)^m*p.2):=by rw [hpD]
         _=(criticalIter d c)^[m] (physicalStrip hd c p):=hMap.symm
         _=_:=by rw [hpy];exact hyF
  have hVpow:(phaseAngle p.2)^(d^m)=u:=by
    have he:=congrArg (globalPhi d hd c) hEq
    rw [physicalStrip_eq_angle_ray,ray_phi_any (globalChart d hd) (norm_phaseAngle _) ht0,
      ray_phi_any (globalChart d hd) hu ht0] at he
    have hPhase:=mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') he
    rw [show (d:ℝ)^m=(d^m:ℕ) by norm_cast,phaseAngle_pow] at hPhase
    exact hPhase
  let v:E:=⟨phaseAngle p.2,hVpow⟩
  have hRay:rayPt χ c (v:ℂ) p.1=y:=by
    rw [show (v:ℂ)=phaseAngle p.2 from rfl,←physicalStrip_eq_angle_ray];exact hpy
  have hOut:=hδTail (show p.1 ∈ Ioc 0 δ from ⟨hp,hpδ⟩) v
  rw [hRay] at hOut
  exact hOut (ball_subset_closedBall hy)

end GeneralMultibrot.ActualLandingLiftSurjective
end PartActualLandingLiftSurjective

section PartActualNarrowBoundaryArm
/- A true filled boundary point of the selected narrow puzzle has
a selected A-arm with a literal affine endpoint. The proof is
local to the open raw component and works even if the old mark
is globally a critical value of the full polynomial return. -/
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowFixedStrips
open GeneralMultibrot.ActualNarrowEndpointCapture GeneralMultibrot.ActualNarrowAllowedDigits
open GeneralMultibrot.ActualNarrowIteratedCore GeneralMultibrot.ActualLandingLiftSurjective
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualSectorSample GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.DynamicalRays GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNarrowBoundaryArm
set_option maxHeartbeats 2000000

lemma closure_component_mem_of_open {X:Type*}[TopologicalSpace X][LocallyConnectedSpace X]
    {U:Set X}(hU:IsOpen U){a x:X}
    (hx:x ∈ closure (connectedComponentIn U a))(hxU:x ∈ U):x ∈ connectedComponentIn U a:=by
  obtain ⟨y,hyx,hya⟩:=mem_closure_iff.1 hx (connectedComponentIn U x) hU.connectedComponentIn (mem_connectedComponentIn hxU)
  rw [connectedComponentIn_eq hya,←connectedComponentIn_eq hyx]
  exact mem_connectedComponentIn hxU

/-- Without any regularity assumption, each genuine filled source
boundary point maps to the old target vertex and remains in the
enlarged actual open raw component. -/
theorem actual_narrow_nonopen_filled_boundary {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){x:ℂ}
    (hx:x ∈ closure (narrowPuzzle hd c n A B))(hxK:x ∈ filledJuliaSet d c)
    (hxOut:x∉narrowPuzzle hd c n A B):
    (criticalIter d c)^[n] x=q∧x ∈ backwardSource d c n 0 V q:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let R:=sectorBelow hd c A B 1 q
  let U:=backwardSource d c n 0 V q
  let W:=narrowPuzzle hd c n A B
  have hW:W=connectedComponentIn (F⁻¹' R) (narrowSample hd c n A B):=actual_narrow_puzzle_eq_raw_component hd G.hc G.hAB G.hB1 G.hA G.hB G.hAP
  have hPart:W⊆U:=by rw [show W=narrowPuzzle hd c n A B from rfl,Gate.narrowPuzzle_eq G];exact inter_subset_left
  have hWR:F '' W⊆R:=by rintro _ ⟨z,hz,rfl⟩;rw [hW] at hz;exact connectedComponentIn_subset (F⁻¹' R) (narrowSample hd c n A B) hz
  have hxR:F x ∈ closure R:=closure_mono hWR (mem_closure_image (return_continuous d c n).continuousAt hx)
  have hxFK:F x ∈ filledJuliaSet d c:=by
    have hf:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
      intro z hz;change z ∈ (criticalIter d c)⁻¹' filledJuliaSet d c;rwa [preimage_filledJuliaSet hd]
    exact hf.iterate n hxK
  have hFix:F x=q:=by
    by_contra hne
    have hxR':F x ∈ R:=actual_inner_closure_nonmark G hxR hxFK hne
    have hRo:IsOpen R:=(actual_truncated_sector_jordan_domain hd G.hc one_pos G.hAB G.hB1 G.landingA G.landingB).isOpen
    apply hxOut
    change x ∈ W
    rw [hW]
    apply closure_component_mem_of_open (hRo.preimage (return_continuous d c n)) _ hxR'
    rwa [←hW]
  refine ⟨hFix,?_⟩
  have hxU:x ∈ closure U:=closure_mono hPart hx
  have hxV:F x ∈ V:=by rw [hFix];exact G.hqV
  apply closure_component_mem_of_open (G.hVo.preimage (return_continuous d c n))
  · simpa only [U,backwardSource,Nat.sub_zero,iterate_zero,id_eq] using hxU
  · exact hxV

/-- Every actual filled puzzle boundary point is the landing of
the A-arm of an actual allowed left strip, including at the
critical parameter where the old target may be globally branched. -/
theorem actual_narrow_boundary_selected_Aarm {d n:ℕ}{hd:2 ≤ d}{c q:ℂ}{A B:ℝ}{P V:Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V){jA jB:ℤ}
    (hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    {x:ℂ}(hx:x ∈ closure (narrowPuzzle hd c n A B))(hxK:x ∈ filledJuliaSet d c)
    (hxOut:x∉narrowPuzzle hd c n A B):
    ∃j ∈ allowedDigits hd c n A B jA jB,
      Tendsto (fun t =>physicalStrip hd c (t,(A+j)/(d:ℝ)^n)) (𝓝[>]0) (𝓝 x):=by
  let D:ℝ:=(d:ℝ)^n
  let U:=backwardSource d c n 0 V q
  have hD:0<D:=by positivity
  obtain ⟨hxF,hxU⟩:=actual_narrow_nonopen_filled_boundary G hx hxK hxOut
  have hAL:Tendsto (rayPt (fun p =>globalChi d hd p.1 p.2) c (phaseAngle A)) (𝓝[>]0) (𝓝 q):=by
    simpa only [physicalStrip_eq_angle_ray] using G.landingA
  obtain ⟨v,hv,hvPow,hvL⟩:=actual_landing_lift_surjective hd G.hc (norm_phaseAngle A) hAL hxF
  obtain ⟨θ,hθ⟩:=exists_real_angle hv
  obtain ⟨k,hkA,hk1⟩:=normalize_angle_interval A θ
  let γ:=θ+k
  have hγV:phaseAngle γ=v:=((phaseAngle_eq_iff).2 ⟨k,rfl⟩).trans hθ
  have hγPow:(phaseAngle γ)^(d^n)=phaseAngle A:=by rw [hγV];exact hvPow
  have hγL:Tendsto (fun t =>physicalStrip hd c (t,γ)) (𝓝[>]0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray,hγV]
    exact hvL
  have hEqφ:phaseAngle (D*γ)=phaseAngle A:=by
    rw [show D=(d^n:ℕ) by simp [D],phaseAngle_pow];exact hγPow
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hEqφ
  have hγ1:γ<A+1:=hk1
  have hE:0<min ((B-A)/D) (A+1-γ):=lt_min (div_pos (sub_pos.mpr G.hAB) hD) (sub_pos.mpr hγ1)
  obtain ⟨s,hs,e,he,hz⟩:=actual_right_ray_sample hd G.hc (one_div_pos.mpr hD) hE hγL (G.phase_open 0) hxU
  have heD:e<(B-A)/D:=he.2.trans_le (min_le_left _ _)
  have he1:e<A+1-γ:=he.2.trans_le (min_le_right _ _)
  let t:=D*s
  let b:=A+D*e
  have ht:t ∈ Ioo 0 1:=⟨mul_pos hD hs.1,by dsimp [t];simpa [mul_comm] using (lt_div_iff₀ hD).1 hs.2⟩
  have hb:b ∈ Ioo A B:=⟨by dsimp [b];linarith [mul_pos hD he.1],by dsimp [b];nlinarith [(lt_div_iff₀ hD).1 heD]⟩
  have hMap:(criticalIter d c)^[n] (physicalStrip hd c (s,γ+e))=physicalStrip hd c (t,b):=by
    rw [physicalStrip_iterate hd G.hc hs.1 n]
    change physicalStrip hd c (t,D*(γ+e))=_
    rw [show D*(γ+e)=b+j by dsimp [b];nlinarith [hj],physical_turn]
  obtain ⟨_,_,hDis,_,hLeft,hRight⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  have hbR:physicalStrip hd c (t,b) ∈ sectorBelow hd c A B 1 q:=by
    refine ⟨hLeft ⟨(t,b),⟨ht.1,hb⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (t,b))<1
    rw [physicalStrip_green hd G.hc ht.1]
    exact ht.2
  have hW:physicalStrip hd c (s,γ+e) ∈ narrowPuzzle hd c n A B:=by
    rw [Gate.narrowPuzzle_eq G]
    refine ⟨hz,?_⟩
    change (criticalIter d c)^[n] (physicalStrip hd c (s,γ+e)) ∈ sectorBelow hd c A B 1 q
    rwa [hMap]
  have hWS:physicalStrip hd c (s,γ+e) ∈ sectorBelow hd c A B 1 q:=by
    rw [Gate.narrowPuzzle_eq G] at hW
    exact Gate.first_core_in_sector G hW
  have hγB:γ<B:=by
    by_contra! h
    have hsAng:γ+e ∈ Ioo B (A+1):=⟨by linarith [he.1],by linarith⟩
    exact disjoint_left.1 hDis hWS.1 (hRight ⟨(s,γ+e),⟨hs.1,hsAng⟩,rfl⟩)
  have hγA:A ≤ γ:=hkA
  have hjA':(jA:ℝ) ≤ j:=by change D*A=A+jA at hjA;linarith [mul_le_mul_of_nonneg_left hγA hD.le,hj]
  have hjB':(j:ℝ)<jB+1:=by change D*B=B+jB at hjB;linarith [mul_lt_mul_of_pos_left hγB hD,hj,G.hB1]
  have hJbounds:j ∈ Icc jA jB:=by
    have hL:jA ≤ j:=by exact_mod_cast hjA'
    have hR:j<jB+1:=by exact_mod_cast hjB'
    exact ⟨hL,by omega⟩
  have hS:t/D=s:=by dsimp [t];field_simp
  have hAng:(b+(j:ℝ))/D=γ+e:=by apply (div_eq_iff hD.ne').2;dsimp [b];nlinarith
  have hW':physicalStrip hd c (t/D,(b+j)/D) ∈ narrowPuzzle hd c n A B:=by rw [hS,hAng];exact hW
  have hSel:digitSample hd c n A B j ∈ narrowPuzzle hd c n A B:=(digit_strip_const G j ht hb).1 hW'
  have hγEq:(A+(j:ℝ))/D=γ:=(div_eq_iff hD.ne').2 (by linarith [hj])
  exact ⟨j,⟨hJbounds,hSel⟩,by rw [hγEq];exact hγL⟩

end GeneralMultibrot.ActualNarrowBoundaryArm
end PartActualNarrowBoundaryArm
