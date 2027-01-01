/- Match a finite TRUE periodic-ray fan with its finite strictly
nested multiplier-cylinder contours. Each genuine open angular gap
is assigned the band immediately after its first ray, by analytic
increasing-side samples and connectedness of the physical local
Jordan sector. Decreasing-side samples identify its next ray. -/
module
public import GeneralMultibrot.ActualAKLSContactRepDomain
public import GeneralMultibrot.ActualAKLSAccessSideSamples
public import GeneralMultibrot.ActualAKLSGapBandIncidence

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback GeneralMultibrot.ActualAKLSAnalyticAnnularContour
open GeneralMultibrot.ActualAKLSContactQuotientGeometry GeneralMultibrot.ActualAKLSContactRepDomain
open GeneralMultibrot.ActualAKLSPhysicalQuotientRep GeneralMultibrot.ActualAKLSContactContourNesting
open GeneralMultibrot.ActualAKLSAccessSideSamples GeneralMultibrot.ActualAKLSGapBandIncidence
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualMultiStarSectorIncidence
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualAKLSContactGapAssignment
set_option maxHeartbeats 4500000

structure ContactCoordinate (d:ℕ) (hd:2≤d)(a x:ℂ)(n:ℕ) where
  ψ:ℂ≃ₜℂ
  v:ℂ
  vpos:0<v.re
  R : ℝ
  r : ℝ
  Rpos:0<R
  rpos:0<r
  ψ0:ψ x=0
  ψd:DifferentiableOn ℂ ψ (ball x R)
  ψmaps:MapsTo ψ (ball x R) (ball 0 r)
  lin:∀w∈ball (0:ℂ) r,(criticalIter d a)^[n] (ψ.symm ((exp v)⁻¹*w))=ψ.symm w

structure RayContour {d:ℕ}{hd:2≤d}{a x:ℂ}{n:ℕ}(C:ContactCoordinate d hd a x n) where
  angle:ℝ
  per:(phaseAngle angle)^(d^n)=phaseAngle angle
  land:angle∈landingAngles d hd a x
  L:ℝ→ ℂ
  Lc:Continuous L
  LS:∀t,L (t+1)=L t+C.v
  T:ℝ
  LE:∀t≤T,exp (L t)=C.ψ (realRayTime d hd a (phaseAngle angle) n t)
  h : ℝ
  h₀ : ℝ
  hpos:0<h
  h₀pos:0<h₀
  Q:ℂ→ ℂ
  Qd:DifferentiableOn ℂ Q (annularBand h)
  Qcal:∀t:ℝ,Q (exp (angularDeck*(t:ℂ)))=quotient C.v (L t)
  F:ℂ≃ₜℂ
  shift:ℤ
  Fcal:∀w∈annularBand h₀,F w=transverse C.v^shift*Q w

namespace RayContour
variable {d:ℕ}{hd:2≤d}{a x:ℂ}{n:ℕ}{C:ContactCoordinate d hd a x n}

lemma circle_cal (A:RayContour C)(t:ℝ):
    A.F (exp (angularDeck*(t:ℂ)))=transverse C.v^A.shift*quotient C.v (A.L t):=by
  have hN:‖exp (angularDeck*(t:ℂ))‖=1:=by rw [norm_exp];unfold angularDeck;simp [mul_re,mul_im]
  have hB:exp (angularDeck*(t:ℂ))∈annularBand A.h₀:=by
    change _<‖exp (angularDeck*(t:ℂ))‖∧‖exp (angularDeck*(t:ℂ))‖<_
    rw [hN];exact ⟨Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.2 A.h₀pos)),
      Real.one_lt_exp_iff.2 (mul_pos Real.two_pi_pos A.h₀pos)⟩
  rw [A.Fcal _ hB,A.Qcal]

lemma low_inverse (A:RayContour C)(t:ℝ) (ht:t≤A.T):
    C.ψ.symm (exp (A.L t))=realRayTime d hd a (phaseAngle A.angle) n t:=by
  rw [A.LE _ ht,C.ψ.symm_apply_apply]

lemma real_lands (A:RayContour C) (hn:0<n):
    Tendsto (realRayTime d hd a (phaseAngle A.angle) n) atBot (𝓝 x):=by
  have hD:1<(d:ℝ)^n:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hl:0<Real.log ((d:ℝ)^n):=Real.log_pos hD
  have hT:Tendsto (fun t:ℝ=>Real.exp (t*Real.log ((d:ℝ)^n))) atBot (𝓝 0):=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_pos hl).2 tendsto_id)
  exact A.land.comp (tendsto_nhdsWithin_iff.2 ⟨hT,Filter.Eventually.of_forall fun t=>Real.exp_pos _⟩)

theorem sample_both (A:RayContour C) (hn:0<n) (ha:a∈multibrotSet d) (hx:x∈filledJuliaSet d a)
    {δ ε:ℝ}(hδ:0<δ) (hε:0<ε)
    {W:Set ℂ}(hW:IsOpen W) (hWall:contour A.F⊆W):
    (∃z l:ℂ,z∈ball x (min δ C.R)∧z∈exteriorSector hd a A.angle (A.angle+ε)∧exp l=C.ψ z∧
      quotient C.v l∈W∩disk A.F)∧
    ∃z l:ℂ,z∈ball x (min δ C.R)∧z∈exteriorSector hd a (A.angle-ε) A.angle∧exp l=C.ψ z∧
      quotient C.v l∈W∧quotient C.v l∉closedDisk A.F:=by
  have hRpos:0<min δ C.R:=lt_min hδ C.Rpos
  obtain ⟨T,hT⟩:=eventually_atBot.1 ((A.real_lands hn).eventually (ball_mem_nhds x hRpos))
  let s:=min T A.T-1
  have hsT:s≤T:=by dsimp [s];linarith [min_le_left T A.T]
  have hsA:s<A.T:=by dsimp [s];linarith [min_le_right T A.T]
  have hRT:=hT s hsT
  have hW':A.F (exp (angularDeck*(s:ℂ)))∈W:=hWall
    (mem_image_of_mem A.F (mem_sphere_zero_iff_norm.2 (by rw [norm_exp];unfold angularDeck;simp [mul_re,mul_im])))
  exact actual_both_access_side_samples hd hn ha hRpos A.hpos hε (C.ψd.mono (ball_subset_ball (min_le_right _ _)))
    (C.ψ.injective.injOn) C.ψ0 hx A.Qd A.Lc A.Qcal hsA A.LE hRT A.F A.h₀pos A.shift A.Fcal hW hW'

end RayContour

def band (F:ℕ→ ℂ≃ₜℂ)(i:ℕ):Set ℂ:=disk (F i)\closedDisk (F (i+1))

lemma band_subset_fundamental {F:ℕ→ ℂ≃ₜℂ}{q i:ℕ}(hi:i<q)
    (hNest:∀j k,j<k→ k≤q→ closedDisk (F k)⊆disk (F j)):
    band F i⊆disk (F 0)\closedDisk (F q):=by
  intro z hz
  refine ⟨?_,?_⟩
  · by_cases hi0:i=0
    · simpa [hi0] using hz.1
    · have hs:=hNest 0 i (Nat.pos_of_ne_zero hi0) hi.le
      exact hs (by rw [←closure_disk];exact subset_closure hz.1)
  · intro hZ
    by_cases hEq:i+1=q
    · exact hz.2 (hEq.symm ▸ hZ)
    · have hL:i+1<q:=lt_of_le_of_ne hi hEq
      exact hz.2 (by rw [←closure_disk];exact subset_closure (hNest _ _ hL le_rfl hZ))

lemma actual_distinct_bands {F:ℕ→ ℂ≃ₜℂ}{q i j:ℕ}(hi:i<q) (hj:j<q)
    (hNest:∀l k,l<k→ k≤q→ closedDisk (F k)⊆disk (F l)) (hne:i≠j):
    Disjoint (band F i) (band F j):=by
  apply disjoint_left.2
  intro z hz hz'
  rcases lt_or_gt_of_ne hne with hij|hji
  · have hsub:disk (F j)⊆closedDisk (F (i+1)):=by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h|h
      · rw [show i+1=j by omega];exact closure_disk _ ▸ subset_closure
      · exact (show disk (F j)⊆closedDisk (F j) from closure_disk _ ▸ subset_closure).trans
          ((hNest _ _ h hj.le).trans (closure_disk _ ▸ subset_closure))
    exact hz.2 (hsub hz'.1)
  · have hsub:disk (F i)⊆closedDisk (F (j+1)):=by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hji) with h|h
      · rw [show j+1=i by omega];exact closure_disk _ ▸ subset_closure
      · exact (show disk (F i)⊆closedDisk (F i) from closure_disk _ ▸ subset_closure).trans
          ((hNest _ _ h hi.le).trans (closure_disk _ ▸ subset_closure))
    exact hz'.2 (hsub hz.1)


structure ContactFan {d:ℕ}{hd:2≤d}{a x:ℂ}{n:ℕ}(C:ContactCoordinate d hd a x n)(q:ℕ) where
  R:ℕ→ RayContour C
  qpos:0<q
  F0:(0:ℂ)∈disk (R 0).F
  last:(R q).F=scaledHomeo (transverse C.v) (norm_pos_iff.1 (transverse_norm_lt_one C.vpos).1) 1 (R 0).F
  nest:∀i j,i<j→ j≤q→ closedDisk (R j).F⊆disk (R i).F

namespace ContactFan
variable {d:ℕ}{hd:2≤d}{a x:ℂ}{n:ℕ}{C:ContactCoordinate d hd a x n}{q:ℕ}

def F (D:ContactFan C q)(i:ℕ):ℂ≃ₜℂ:=(D.R i).F
def A (D:ContactFan C q):Set ℂ:=disk (D.F 0)\closedDisk (D.F q)
def rep (D:ContactFan C q)(z:ℂ):ℂ:=representative C.v D.A (C.ψ z)

lemma last_closed (D:ContactFan C q):closedDisk (D.F q)=scale (transverse C.v) 1 (closedDisk (D.F 0)):=by
  unfold F;rw [D.last,scaled_closedDisk]

lemma fundamental_eq (D:ContactFan C q):D.A=fundamentalBand C.v (D.F 0):=by
  unfold A fundamentalBand;rw [D.last_closed]

lemma gap_off (D:ContactFan C q) (ha:a∈multibrotSet d){A B:ℝ}
    (hG:NextGap (landingAngles d hd a x) A B) (hB1:B<A+1)
    {z:ℂ}(hz:z∈gapSector hd a x A B)(j:ℕ)(t:ℝ):
    z≠realRayTime d hd a (phaseAngle (D.R j).angle) n t:=by
  intro he
  have hNo:=complete_star_avoids_adjacent_sector hd ha hG hB1
  have hMem:realRayTime d hd a (phaseAngle (D.R j).angle) n t∈star d hd a x:=by
    apply mem_iUnion₂.2
    refine ⟨_,⟨norm_phaseAngle _,(D.R j).land⟩,?_⟩
    exact Or.inr ⟨_,Real.exp_pos _,rfl⟩
  exact disjoint_left.1 hNo (he.symm ▸ hMem) hz

lemma gap_not_vertex (D:ContactFan C q) (ha:a∈multibrotSet d){A B:ℝ}
    (hG:NextGap (landingAngles d hd a x) A B) (hB1:B<A+1)
    {z:ℂ}(hz:z∈gapSector hd a x A B):z≠x:=by
  intro he
  have hNo:=complete_star_avoids_adjacent_sector hd ha hG hB1
  have hMem:x∈star d hd a x:=mem_iUnion₂.2 ⟨phaseAngle A,⟨norm_phaseAngle A,hG.1⟩,Or.inl rfl⟩
  exact disjoint_left.1 hNo (he.symm ▸ hMem) hz

lemma gap_rep_domain (D:ContactFan C q) (hn:0<n) (ha:a∈multibrotSet d){A B:ℝ}
    (hG:NextGap (landingAngles d hd a x) A B) (hB1:B<A+1)
    {z:ℂ}(hz:z∈gapSector hd a x A B∩ball x C.R):
    C.ψ z∈repDomain C.v D.A:=by
  rw [D.fundamental_eq]
  have hz0:C.ψ z≠0:=fun h=>D.gap_not_vertex ha hG hB1 hz.1 (C.ψ.injective (h.trans C.ψ0.symm))
  refine actual_contact_member_rep_domain hd hn ha (norm_phaseAngle _) (D.R 0).per C.vpos C.rpos
    C.lin (D.R 0).LS (D.R 0).low_inverse _ (D.R 0).shift (D.R 0).circle_cal D.F0 ?_
    (C.ψmaps hz.2) hz0 ?_
  · change scale (transverse C.v) 1 (closedDisk (D.F 0))⊆disk (D.F 0)
    rw [←D.last_closed]
    exact D.nest 0 q D.qpos le_rfl
  · intro t
    rw [C.ψ.symm_apply_apply]
    exact D.gap_off ha hG hB1 hz.1 0 t

lemma gap_rep_cont (D:ContactFan C q) (hn:0<n) (ha:a∈multibrotSet d){A B:ℝ}
    (hG:NextGap (landingAngles d hd a x) A B) (hB1:B<A+1):
    ContinuousOn D.rep (gapSector hd a x A B∩ball x C.R):=by
  have hAo:IsOpen D.A:=((D.F 0).isOpenMap _ isOpen_ball).inter
    (((isCompact_closedBall (0:ℂ) 1).image (D.F q).continuous).isClosed.isOpen_compl)
  exact (actual_representative_continuousOn hAo).comp C.ψ.continuous.continuousOn
    (fun z hz=>D.gap_rep_domain hn ha hG hB1 hz)

lemma gap_rep_off (D:ContactFan C q) (hn:0<n) (ha:a∈multibrotSet d){A B:ℝ}
    (hG:NextGap (landingAngles d hd a x) A B) (hB1:B<A+1)
    (j:ℕ)(z:ℂ) (hz:z∈gapSector hd a x A B∩ball x C.R):
    D.rep z∉contour (D.F j):=by
  refine actual_contact_representative_avoids_contour hd hn ha (norm_phaseAngle _) (D.R j).per C.vpos C.rpos C.lin
    (D.R j).LS (D.R j).low_inverse _ (D.R j).shift (D.R j).circle_cal (C.ψmaps hz.2)
    (D.gap_rep_domain hn ha hG hB1 hz) ?_
  intro t;rw [C.ψ.symm_apply_apply]
  exact D.gap_off ha hG hB1 hz.1 j t

theorem actual_positive_gap_band (D:ContactFan C q) (hn:0<n) (ha:a∈multibrotSet d) (hx:x∈filledJuliaSet d a)
    {A B:ℝ}(hG:NextGap (landingAngles d hd a x) A B) (hB1:B<A+1)
    {i:ℕ}(hi:i<q) (hA:(D.R i).angle=A):
    ∃δ>0,MapsTo D.rep (gapSector hd a x A B∩ball x δ) (band D.F i):=by
  have hAL:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>]0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>]0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hAB:=hG.2.2.1
  refine actual_local_gap_band hd ha hAB hB1 hAL hBL C.Rpos (D.gap_rep_cont hn ha hG hB1)
    (D.F i) (D.F (i+1)) (D.gap_rep_off hn ha hG hB1 i) (D.gap_rep_off hn ha hG hB1 (i+1)) ?_
  intro δ hδ
  let W:=(closedDisk (D.F (i+1)))ᶜ
  have hW:IsOpen W:=((isCompact_closedBall (0:ℂ) 1).image (D.F (i+1)).continuous).isClosed.isOpen_compl
  have hWall:contour (D.R i).F⊆W:=by
    intro z hz hZ
    have hz':z∈frontier (disk (D.F i)):=frontier_disk _ ▸ hz
    have hIn:z∈disk (D.F i):=D.nest i (i+1) (by omega) hi hZ
    exact hz'.2 (((D.F i).isOpenMap _ isOpen_ball).interior_eq.symm ▸ hIn)
  obtain ⟨⟨z,l,hz,hzs,hle,hlQ⟩,_⟩:=(D.R i).sample_both hn ha hx hδ (sub_pos.2 hAB) hW hWall
  rw [hA,add_sub_cancel] at hzs
  have hzG:z∈gapSector hd a x A B:=(dynamical_ray_pair_two_components hd ha hAB hB1 hAL hBL).2.2.2.2.1 hzs
  have hzR:z∈gapSector hd a x A B∩ball x C.R:=⟨hzG,ball_subset_ball (min_le_right _ _) hz⟩
  have hlBand:quotient C.v l∈band D.F i:=⟨hlQ.2,hlQ.1⟩
  have hlRep:represents C.v D.A (C.ψ z) (quotient C.v l):=
    ⟨band_subset_fundamental hi D.nest hlBand,l,hle,rfl⟩
  refine ⟨z,⟨hzG,ball_subset_ball (min_le_left _ _) hz⟩,?_⟩
  rw [show D.rep z=quotient C.v l from representative_eq (D.gap_rep_domain hn ha hG hB1 hzR) hlRep]
  exact hlBand

theorem actual_negative_gap_band (D:ContactFan C q) (hn:0<n) (ha:a∈multibrotSet d) (hx:x∈filledJuliaSet d a)
    {A B:ℝ}(hG:NextGap (landingAngles d hd a x) A B) (hB1:B<A+1)
    {j:ℕ}(hj:0<j) (hjQ:j≤q) (hB:(D.R j).angle=B):
    ∃δ>0,MapsTo D.rep (gapSector hd a x A B∩ball x δ) (band D.F (j-1)):=by
  have hAL:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>]0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>]0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hAB:=hG.2.2.1
  have hJ:j-1+1=j:=by omega
  rw [band,hJ]
  refine actual_local_gap_band hd ha hAB hB1 hAL hBL C.Rpos (D.gap_rep_cont hn ha hG hB1)
    (D.F (j-1)) (D.F j) (D.gap_rep_off hn ha hG hB1 (j-1)) (D.gap_rep_off hn ha hG hB1 j) ?_
  intro δ hδ
  let W:=disk (D.F (j-1))
  have hW:IsOpen W:=(D.F (j-1)).isOpenMap _ isOpen_ball
  have hWall:contour (D.R j).F⊆W:=fun z hz=>D.nest (j-1) j (by omega) hjQ
    (by rw [←closure_disk];exact frontier_subset_closure (frontier_disk _ ▸ hz))
  obtain ⟨_,z,l,hz,hzs,hle,hlQ,hlOff⟩:=(D.R j).sample_both hn ha hx hδ (sub_pos.2 hAB) hW hWall
  rw [hB,sub_sub_cancel] at hzs
  have hzG:z∈gapSector hd a x A B:=(dynamical_ray_pair_two_components hd ha hAB hB1 hAL hBL).2.2.2.2.1 hzs
  have hzR:z∈gapSector hd a x A B∩ball x C.R:=⟨hzG,ball_subset_ball (min_le_right _ _) hz⟩
  have hlBand:quotient C.v l∈band D.F (j-1):=by rw [band,hJ];exact ⟨hlQ,hlOff⟩
  have hlRep:represents C.v D.A (C.ψ z) (quotient C.v l):=
    ⟨band_subset_fundamental (by omega:j-1<q) D.nest hlBand,l,hle,rfl⟩
  refine ⟨z,⟨hzG,ball_subset_ball (min_le_left _ _) hz⟩,?_⟩
  rw [show D.rep z=quotient C.v l from representative_eq (D.gap_rep_domain hn ha hG hB1 hzR) hlRep]
  rwa [←hJ] 

theorem actual_adjacent_ray_contour_indices (D:ContactFan C q) (hn:0<n) (ha:a∈multibrotSet d)
    (hx:x∈filledJuliaSet d a){A B:ℝ}(hG:NextGap (landingAngles d hd a x) A B) (hB1:B<A+1)
    {i j:ℕ}(hi:i<q) (hj:0<j) (hjQ:j≤q) (hA:(D.R i).angle=A) (hB:(D.R j).angle=B):
    j=i+1:=by
  obtain ⟨δ,hδ,hMap⟩:=D.actual_positive_gap_band hn ha hx hG hB1 hi hA
  obtain ⟨ε,hε,hMap'⟩:=D.actual_negative_gap_band hn ha hx hG hB1 hj hjQ hB
  have hAL:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>]0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>]0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hAB:=hG.2.2.1
  obtain ⟨⟨z,l,hz,hzs,_,_⟩,_⟩:=(D.R i).sample_both hn ha hx (lt_min hδ hε) (sub_pos.2 hAB) isOpen_univ
    (subset_univ _)
  rw [hA,add_sub_cancel] at hzs
  have hzG:z∈gapSector hd a x A B:=(dynamical_ray_pair_two_components hd ha hAB hB1 hAL hBL).2.2.2.2.1 hzs
  have hzδ:z∈ball x δ:=ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz
  have hzε:z∈ball x ε:=ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz
  have hI:=hMap ⟨hzG,hzδ⟩
  have hJ:=hMap' ⟨hzG,hzε⟩
  by_contra he
  have hne:i≠j-1:=by omega
  exact disjoint_left.1 (actual_distinct_bands hi (by omega) D.nest hne) hI hJ

end ContactFan
end GeneralMultibrot.ActualAKLSContactGapAssignment
