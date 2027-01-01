/- Restored proof route for actual noncut rank tips and the excluded
side of two actual co-landing rays. Reconstructed, not yet checked. -/
module
public import GeneralMultibrot.ActualB13AuxiliaryLocalBridge
public import GeneralMultibrot.ActualDLSinglePetalNoncut
public import GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualCharacteristicPath GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDLSinglePetalNoncut GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
open GeneralMultibrot.ActualArbitraryChildPhaseNoncut GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRawSectorTarget (sectorBelow)
open GeneralMultibrot.ActualTubeSheetSelection (physical_turn)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

/-- A nonfixed preimage of the common dividing marker in one actual
petal is a genuine noncut point of the full flower. The only petal
incidence is supplied by the actual pairwise common-anchor geometry. -/
theorem actual_bush_noncut_from_single_petal {ι:Type*}[Fintype ι]
    (C:ι→Set ℂ)(hC:∀i,IsCompact (C i))(hCp:∀i,IsPreconnected (C i))
    (hCn:∀i,(C i).Nontrivial)(hBush:IsPreconnected (⋃i,C i))
    {a x:ℂ}{i:ι}(hx:x∈C i)(hxNe:x≠a)
    (hTouch:∀j k,j≠k→C j∩C k⊆{a})
    (hNC:IsPreconnected (C i\{x})):
    IsPreconnected ((⋃i,C i)\{x}) :=by
  classical
  apply actual_finite_single_petal_noncut C hC hCp hCn hBush (i₀:=i) hx
  · intro j hj
    have hji:j=i:=by
      by_contra h
      exact hxNe (mem_singleton_iff.1 (hTouch j i h ⟨hj,hx⟩))
    exact congrArg C hji
  · exact hNC

/-- Genuine fixed-return-mark preimages are noncut in every true
phase, including unreduced positive absolute phase indices. -/
theorem actual_arbitrary_phase_fixed_access_preimage_noncut {d n j:ℕ}
    (hd:2≤d)(hn:0 < n){c b x:ℂ}(hc:c∈RepellingInfinite d)
    (P:MarkedReturnData d n c)
    (hb:b∈(criticalIter d c)^[j] '' littleFill P.L)
    (hx:x∈(criticalIter d c)^[j] '' littleFill P.L)
    (hbFix:(criticalIter d c)^[n] b=b)(hxB:(criticalIter d c)^[n] x=b)
    {A:ℝ}(hA:A∈landingAngles d hd c b)(hAP:(phaseAngle A)^(d^n)=phaseAngle A):
    IsPreconnected (((criticalIter d c)^[j] '' littleFill P.L)\{x}) :=by
  let f:=criticalIter d c
  have hC: f^[j] ''littleFill P.L=f^[j%n] ''littleFill P.L:=
    actual_little_phase_image_mod hd P.L P.component P.connected P.bounded P.zero j
  rw[hC] at hb hx ⊢
  obtain ⟨k,e,he⟩:=actual_arbitrary_little_phase_homeomorph hd hn (Nat.mod_lt _ hn)
    P.L P.component P.connected P.bounded P.full P.skip P.zero
  let b' :=e ⟨b,hb⟩
  let x' :=e ⟨x,hx⟩
  have hbEq:(b':ℂ)=f^[k] b:=he _
  have hxEq:(x':ℂ)=f^[k] x:=he _
  have hbF':f^[n] (b':ℂ)=b':=by rw[hbEq,←iterate_add_apply,Nat.add_comm n k,iterate_add_apply,hbFix]
  have hxF':(f^[n])^[1] (x':ℂ)=b':=by
    rw[iterate_one,hxEq,←iterate_add_apply,Nat.add_comm n k,iterate_add_apply,hxB,←hbEq]
  let B:ℝ:=(d:ℝ)^k*A
  have hB:B∈landingAngles d hd c (b':ℂ):=by
    rw[hbEq];exact GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=k) hd hc.1 hA
  have hBpow:(phaseAngle B)^(d^n)=phaseAngle B:=by
    have hD:(d:ℝ)^k=(d^k:ℕ):=by norm_cast
    rw[show B=(d^k:ℕ)*A from by dsimp[B];rw[hD],phaseAngle_pow,←pow_mul,
      Nat.mul_comm (d^k) (d^n),pow_mul,hAP]
  exact marked_noncut_transfer_homeomorph e ⟨x,hx⟩
    (actual_fixed_access_preimage_noncut hd hn hc P b'.2 x'.2 hbF' hxF' hB hBpow)

/-- For two distinct rays at a genuine noncut x, one of the two
sides is empty of K, including in the d-general situation. -/
theorem actual_noncut_two_ray_excluded_side {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)
    {K:Set ℂ}(hKG:K⊆filledJuliaSet d c)(hx:x∈K)
    (hNC:IsPreconnected (K\{x})):
    Disjoint K (inside hd c x A B)∨Disjoint K (inside hd c x B (A+1)):=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hB
  let U:=inside hd c x A B
  let V:=outside hd c x A B
  have hL:=actual_closed_pair_line hd hc hAL hBL
  obtain ⟨ho,hv,hD,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hOff:K\{x}⊆U∪V:=by
    intro z hz
    have hN:z∈(cut hd c x A B)ᶜ:=by
      intro h
      exact hz.2 (mem_singleton_iff.1 (hL.2 ▸ (show z∈filledJuliaSet d c∩cut hd c x A B from ⟨hKG hz.1,h⟩)))
    exact hCov.symm ▸ hN
  have hxU:x∉U:=fun h=>connectedComponentIn_subset _ _ h (Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩)
  have hxV:x∉V:=fun h=>connectedComponentIn_subset _ _ h (Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩)
  have hVeq:inside hd c x B (A+1)=V:=opposite_sector_eq hd c x A B
  by_cases h:(K\{x}∩U).Nonempty
  · right
    rw[hVeq]
    apply disjoint_left.2
    intro z hz hzV
    exact disjoint_left.1 hD (hNC.subset_left_of_subset_union ho hv hD hOff h ⟨hz,fun e=>hxV (e ▸ hzV)⟩) hzV
  · left
    exact disjoint_left.2 fun z hz hzU=>h ⟨z,⟨hz,fun e=>hxU (e ▸ hzU)⟩,hzU⟩

/-- The two actual rays near an intermediate noncut tip can be
joined by material in one arbitrarily small local region disjoint
from the whole bush, not just the marked petal. -/
theorem actual_noncut_two_ray_physical_bridge {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)
    {K:Set ℂ}(hKG:K⊆filledJuliaSet d c)(hx:x∈K)
    (hNC:IsPreconnected (K\{x})){r:ℝ}(hr:0 < r):
    ∃C:Set ℂ,IsPreconnected C∧C⊆ball x r\K∧
      (∀ᶠ t:ℝ in 𝓝[>]0,physicalStrip hd c (t,A)∈C)∧
      (∀ᶠ t:ℝ in 𝓝[>]0,physicalStrip hd c (t,B)∈C):=by
  have H (a b:ℝ)(hab:a < b)(hb1:b < a+1)
      (ha:a∈landingAngles d hd c x)(hb:b∈landingAngles d hd c x)
      (hNo:Disjoint K (inside hd c x a b)):
      ∃C:Set ℂ,IsPreconnected C∧C⊆ball x r\K∧
        (∀ᶠ t:ℝ in 𝓝[>]0,physicalStrip hd c (t,a)∈C)∧
        (∀ᶠ t:ℝ in 𝓝[>]0,physicalStrip hd c (t,b)∈C):=by
    obtain ⟨δ,hδ,C,hCc,hCs,hTrace⟩:=actual_closed_sector_local_bridge hd hc hab hb1 ha hb hKG hx hNo hr
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>]0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact ha
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>]0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hb
    have hClos:=actual_raw_sector_boundary_closure hd hc hab hb1 one_pos hAL hBL
    have hE (θ:ℝ)(hl:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 x))
        (hBound:∀t∈Ioo (0:ℝ) 1,physicalStrip hd c (t,θ)∈closure (sectorBelow hd c a b 1 x)):
        ∀ᶠ t:ℝ in 𝓝[>]0,physicalStrip hd c (t,θ)∈C:=by
      filter_upwards[Ioo_mem_nhdsGT one_pos,hl.eventually (ball_mem_nhds x hδ)] with t ht htb
      apply hTrace
      refine ⟨⟨closure_mono inter_subset_left (hBound t ht),htb⟩,?_⟩
      intro hz
      have H:=greenPotential_zero_of_mem_filled hd (hKG hz)
      rw[physicalStrip_green hd hc ht.1] at H
      exact ht.1.ne' H
    exact ⟨C,hCc,fun z hz=>⟨(hCs hz).1.2,(hCs hz).2⟩,hE a hAL hClos.2.1,hE b hBL hClos.2.2⟩
  rcases actual_noncut_two_ray_excluded_side hd hc hAB hB1 hA hB hKG hx hNC with h|h
  · exact H A B hAB hB1 hA hB h
  · have hA':A+1∈landingAngles d hd c x:=by simpa only[Int.cast_one] using landingAngles_add_int hA (1:ℤ)
    obtain ⟨C,hC,hCs,hBlog,hAlog⟩:=H B (A+1) hB1 (by linarith) hB hA' h
    have hA0:∀t:ℝ,physicalStrip hd c (t,A+1)=physicalStrip hd c (t,A):=fun t=>by
      simpa only[Int.cast_one] using physical_turn hd c t A (1:ℤ)
    exact ⟨C,hC,hCs,hAlog.mono fun t ht=>hA0 t ▸ ht,hBlog⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
