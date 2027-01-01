/- Turn a true boundary ray into a genuinely INSIDE approach
without changing its actual landing or supposing uniform angular
continuity at Green height zero. Use distance to the complement of
the open physical closeness band at positive height. The resulting
continuous angular nudge goes into the same selected sector, and
the whole arm still has exactly the prescribed finite polynomial
return. -/
module
public import GeneralMultibrot.ActualDLReferenceLocalizedArm

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualInverseSectorExact GeneralMultibrot.ActualOrbitPortraitUnlink
noncomputable section
namespace GeneralMultibrot.ActualDLReferenceRayArm
set_option maxHeartbeats 2100000

/-- A continuous positive angular nudge into the open interval
from A toward B. Physical error is smaller than the actual Green
height, so the actual boundary-ray landing is retained. -/
theorem actual_reference_angular_nudge {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {A B:ℝ}{p:ℂ}(hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p)):
    ∃δ:ℝ→ℝ,Continuous δ∧(∀t>0,0<δ t∧δ t<1)∧
      Tendsto (fun t=>physicalStrip hd c (t,A+δ t*(B-A))) (𝓝[>] 0) (𝓝 p):=by
  let W: Set (ℝ × ℝ):={q|0<q.1}
  let r:ℝ × ℝ→ℂ:=fun q=>physicalStrip hd c (q.1,A+q.2*(B-A))
  let a:ℝ × ℝ→ℂ:=fun q=>physicalStrip hd c (q.1,A)
  have hW:IsOpen W:=isOpen_lt continuous_const continuous_fst
  have rc:ContinuousOn r W:=(continuousOn_physicalStrip hd hc).comp
    (by fun_prop) (fun q hq=>hq)
  have ac:ContinuousOn a W:=(continuousOn_physicalStrip hd hc).comp
    (by fun_prop) (fun q hq=>hq)
  let G:ℝ × ℝ→ℝ × ℝ:=fun q=>(dist (r q) (a q),q.1)
  have Gc:ContinuousOn G W:=(continuous_dist.comp_continuousOn (rc.prodMk ac)).prodMk continuous_fst.continuousOn
  let O:=W∩G⁻¹'{q:ℝ × ℝ|q.1<q.2}
  have hO:IsOpen O:=Gc.isOpen_inter_preimage hW (isOpen_lt continuous_fst continuous_snd)
  have h0(t:ℝ)(ht:0<t):(t,0)∈O:=by
    refine ⟨ht,?_⟩
    change dist (r (t,0)) (a (t,0))<t
    simpa [r,a] using ht
  have hN:Oᶜ.Nonempty:=⟨(0,0),fun hz=>lt_irrefl _ (show (0:ℝ)<0 from hz.1)⟩
  let δ:ℝ→ℝ:=fun t=>min 1 (infDist (t,0) Oᶜ)/2
  have δc:Continuous δ:=(continuous_const.min ((continuous_infDist_pt _).comp
    (continuous_id.prodMk continuous_const))).div_const _
  have δb(t:ℝ)(ht:0<t):0<δ t∧δ t<1:=by
    have he:0< infDist (t,0) Oᶜ:=(hO.isClosed_compl.notMem_iff_infDist_pos hN).mp (by simpa using h0 t ht)
    exact ⟨half_pos (lt_min one_pos he),((half_lt_self (lt_min one_pos he)).trans_le (min_le_left _ _))⟩
  have hNear(t:ℝ)(ht:0<t):dist (physicalStrip hd c (t,A+δ t*(B-A))) (physicalStrip hd c (t,A))<t:=by
    have he:0< infDist (t,0) Oᶜ:=(hO.isClosed_compl.notMem_iff_infDist_pos hN).mp (by simpa using h0 t ht)
    have hh:dist (t,0) (t,δ t)< infDist (t,0) Oᶜ:=by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,zero_sub,abs_neg,abs_of_pos (δb t ht).1,max_eq_right (δb t ht).1.le]
      exact ((half_lt_self (lt_min one_pos he)).trans_le (min_le_right _ _))
    have hO':(t,δ t)∈O:=by simpa using (notMem_of_dist_lt_infDist hh)
    exact hO'.2
  refine ⟨δ,δc,δb,Metric.tendsto_nhdsWithin_nhds.2 ?_⟩
  intro ε hε
  obtain ⟨b,hb,hB⟩:=Metric.tendsto_nhdsWithin_nhds.mp hA (ε/2) (half_pos hε)
  refine ⟨min b (ε/2),lt_min hb (half_pos hε),?_⟩
  intro t ht hdist
  have htp:0<t:=ht
  have htd:t<min b (ε/2):=by simpa [Real.dist_eq,abs_of_pos htp] using hdist
  have hCL:=hB ht (hdist.trans_le (min_le_left _ _))
  have hTr:=dist_triangle (physicalStrip hd c (t,A+δ t*(B-A))) (physicalStrip hd c (t,A)) p
  linarith [hNear t htp,htd.trans_le (min_le_right _ _)]

/-- Interior physical point of an actual ray sector. -/
theorem actual_reference_point_in_sector {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (R:RaySector hd c){t a:ℝ}(ht:0<t)(ha:a∈Ioo R.A R.B):
    physicalStrip hd c (t,a)∈R.reg:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only [physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only [physicalStrip_eq_angle_ray];exact R.Bl
  have hG:0<greenPotential d c (physicalStrip hd c (t,a)):=by rw [physicalStrip_green hd hc ht];exact ht
  exact (exterior_mem_sector_iff hd hc R.AB R.B1 hAL hBL hG).2 ⟨(t,a),⟨ht,ha⟩,rfl⟩

/-- Exact normalized arm approaching the selected boundary
vertex from INSIDE, followed by a true angular connector to the
interior beta ray. Its physical return is inside the corresponding
target sector at all positive times, including the interior beta
endpoint. Both arms have arbitrarily small actual Green height. -/
theorem actual_inside_reference_arm {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (Rs Rt:RaySector hd c)(s:ℕ){A B A' B' H:ℝ}(hH:0<H){j:ℤ}
    (hA':A'=(d:ℝ)^s*A+j)(hB':B'=(d:ℝ)^s*B+j)
    (hAs:A∈Icc Rs.A Rs.B)(hBs:B∈Ioo Rs.A Rs.B)(hAt:A'∈Icc Rt.A Rt.B)(hBt:B'∈Ioo Rt.A Rt.B)
    {p q p' q':ℂ}(hp:(criticalIter d c)^[s] p=p')(hq:(criticalIter d c)^[s] q=q')
    (hqS:q∈Rs.reg)(hqT:q'∈Rt.reg)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q)):
    ∃Γ:Path p q,∃Λ:Path p' q',
      (∀t:I,(criticalIter d c)^[s] (Γ t)=Λ t)∧
      (∀t:I,Γ t∈closure Rs.reg∧Λ t∈closure Rt.reg∧greenPotential d c (Γ t)≤H∧
        greenPotential d c (Λ t)≤(d:ℝ)^s*H)∧
      (∀t:I,0<t→Γ t∈Rs.reg∧Λ t∈Rt.reg)∧
      (∀t∈Ioo (0:I) 1,0<greenPotential d c (Γ t)∧0<greenPotential d c (Λ t)):=by
  obtain ⟨δ,δc,δb,δL⟩:=actual_reference_angular_nudge (B:=B) hc hA
  let r:=fun t=>physicalStrip hd c (t,A+δ t*(B-A))
  have rc:ContinuousOn r (Ioi 0):=(continuousOn_physicalStrip hd hc).comp
    (continuous_id.prodMk (continuous_const.add ((δc.mul_const _)))).continuousOn (fun _ ht=>ht)
  let a:=A+δ H*(B-A)
  let α:Path p (physicalStrip hd c (H,a)):=
    {toFun:=fun t=>extendLanding r p (H*(t:ℝ))
     continuous_toFun:=(continuous_extendLanding rc δL).comp (continuous_const.mul continuous_subtype_val)
     source':=by simp [extendLanding]
     target':=by simp [extendLanding,hH,r,a]}
  let Γ:Path p q:=(α.trans (equipotentialPath (hd:=hd) hc hH a B)).trans (heightRayPath hc hH hB).symm
  have hFc:Continuous ((criticalIter d c)^[s]):=(show Continuous (criticalIter d c) by unfold criticalIter;fun_prop).iterate s
  let Λ:Path p' q':=(Γ.map hFc).cast hp.symm hq.symm
  have hD:0<(d:ℝ)^s:=by positivity
  have hConv (u:ℝ)(hu:0<u)(hu1:u≤1):
      A+u*(B-A)∈Ioo Rs.A Rs.B∧A'+u*(B'-A')∈Ioo Rt.A Rt.B:=by
    constructor
    · constructor <;> nlinarith [hAs.1,hAs.2,hBs.1,hBs.2,
        mul_pos hu (sub_pos.mpr hBs.1),mul_pos hu (sub_pos.mpr hBs.2),
        mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hAs.1),
        mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hAs.2)]
    · constructor <;> nlinarith [hAt.1,hAt.2,hBt.1,hBt.2,
        mul_pos hu (sub_pos.mpr hBt.1),mul_pos hu (sub_pos.mpr hBt.2),
        mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hAt.1),
        mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hAt.2)]
  have hPoint(t u:ℝ)(ht:0<t)(hu:0<u)(hu1:u≤1):
      physicalStrip hd c (t,A+u*(B-A))∈Rs.reg∧
      (criticalIter d c)^[s] (physicalStrip hd c (t,A+u*(B-A)))∈Rt.reg:=by
    refine ⟨actual_reference_point_in_sector hc Rs ht (hConv u hu hu1).1,?_⟩
    rw [physicalStrip_iterate hd hc ht]
    have he:physicalStrip hd c ((d:ℝ)^s*t,(d:ℝ)^s*(A+u*(B-A)))=
        physicalStrip hd c ((d:ℝ)^s*t,A'+u*(B'-A')):=by
      apply (physicalStrip_fibers hd hc (mul_pos hD ht) (mul_pos hD ht)).mpr
      refine ⟨rfl,j,?_⟩;rw [hA',hB'];ring
    rw [he]
    exact actual_reference_point_in_sector hc Rt (mul_pos hD ht) (hConv u hu hu1).2
  have haα(t:I)(ht:0<t):α t∈Rs.reg∧(criticalIter d c)^[s] (α t)∈Rt.reg:=by
    change extendLanding r p (H*(t:ℝ))∈Rs.reg∧(criticalIter d c)^[s] (extendLanding r p (H*(t:ℝ)))∈Rt.reg
    rw [extendLanding,if_pos (mul_pos hH ht)]
    exact hPoint _ _ (mul_pos hH ht) (δb _ (mul_pos hH ht)).1 (δb _ (mul_pos hH ht)).2.le
  have haG(t:I):greenPotential d c (α t)=H*(t:ℝ):=by
    by_cases ht:0<t
    · change greenPotential d c (extendLanding r p (H*(t:ℝ)))=_
      rw [extendLanding,if_pos (mul_pos hH ht)]
      exact physicalStrip_green hd hc (mul_pos hH ht)
    · have he:t=0:=Subtype.ext (le_antisymm (not_lt.mp ht) t.2.1)
      rw [he,α.source]
      simpa [completedRay,extendLanding] using completedRay_green hd hc hA 0 le_rfl
  have hEq(t:I):equipotentialPath (hd:=hd) hc hH a B t∈Rs.reg∧
      (criticalIter d c)^[s] (equipotentialPath (hd:=hd) hc hH a B t)∈Rt.reg:=by
    let u:=δ H+(t:ℝ)*(1-δ H)
    have hu:0<u:=add_pos_of_pos_of_nonneg (δb H hH).1 (mul_nonneg t.2.1 (sub_nonneg.mpr (δb H hH).2.le))
    have hu1:u≤1:=by dsimp [u];nlinarith [t.2.2,mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr (δb H hH).2.le)]
    have he:a+(t:ℝ)*(B-a)=A+u*(B-A):=by dsimp [a,u];ring
    change physicalStrip hd c (H,a+(t:ℝ)*(B-a))∈Rs.reg∧
      (criticalIter d c)^[s] (physicalStrip hd c (H,a+(t:ℝ)*(B-a)))∈Rt.reg
    rw [he];exact hPoint H u hH hu hu1
  have hLast(t:I):heightRayPath hc hH hB t∈Rs.reg∧
      (criticalIter d c)^[s] (heightRayPath hc hH hB t)∈Rt.reg:=by
    by_cases ht:0<t
    · change completedRay hd c B q (H*(t:ℝ))∈Rs.reg∧
        (criticalIter d c)^[s] (completedRay hd c B q (H*(t:ℝ)))∈Rt.reg
      rw [completedRay,extendLanding,if_pos (mul_pos hH ht)]
      simpa using hPoint (H*(t:ℝ)) 1 (mul_pos hH ht) one_pos le_rfl
    · have he:t=0:=Subtype.ext (le_antisymm (not_lt.mp ht) t.2.1)
      rw [he,(heightRayPath hc hH hB).source,hq]
      exact ⟨hqS,hqT⟩
  have hInside(t:I)(ht:0<t):Γ t∈Rs.reg∧(criticalIter d c)^[s] (Γ t)∈Rt.reg:=by
    have ht0:0<(t:ℝ):=ht
    unfold Γ;rw [Path.trans_apply];split_ifs
    · rw [Path.trans_apply];split_ifs
      · exact haα _ (by change 0<2*(2*(t:ℝ));linarith)
      · exact hEq _
    · exact hLast _
  have hGUpper(t:I):greenPotential d c (Γ t)≤H:=by
    unfold Γ;rw [Path.trans_apply];split_ifs
    · rw [Path.trans_apply];split_ifs
      · rw [haG];exact mul_le_of_le_one_right hH.le (unitInterval.le_one _)
      · exact le_of_eq (physicalStrip_green hd hc hH)
    · change greenPotential d c (heightRayPath hc hH hB _)≤H
      rw [show ∀t:I,greenPotential d c (heightRayPath hc hH hB t)=H*(t:ℝ) from
        fun t=>completedRay_green hd hc hB _ (mul_nonneg hH.le t.2.1)]
      exact mul_le_of_le_one_right hH.le (unitInterval.le_one _)
  have hGPos(t:I)(ht:t∈Ioo (0:I) 1):0<greenPotential d c (Γ t):=by
    have ht0:0<(t:ℝ):=ht.1
    have ht1:(t:ℝ)<1:=ht.2
    unfold Γ;rw [Path.trans_apply];split_ifs
    · rw [Path.trans_apply];split_ifs
      · rw [haG];exact mul_pos hH (by change 0<2*(2*(t:ℝ));linarith [ht0])
      · rw [show greenPotential d c (equipotentialPath (hd:=hd) hc hH a B _)=H from physicalStrip_green hd hc hH];exact hH
    · change 0<greenPotential d c (heightRayPath hc hH hB _)
      rw [show ∀t:I,greenPotential d c (heightRayPath hc hH hB t)=H*(t:ℝ) from
        fun t=>completedRay_green hd hc hB _ (mul_nonneg hH.le t.2.1)]
      exact mul_pos hH (by change 0<1-(2*(t:ℝ)-1);linarith [ht1])
  have hMatch(t:I):(criticalIter d c)^[s] (Γ t)=Λ t:=rfl
  refine ⟨Γ,Λ,hMatch,?_,fun t ht=>⟨(hInside t ht).1,(hMatch t) ▸ (hInside t ht).2⟩,?_⟩
  · intro t
    have hCL0:(0:I)∈closure (Ioo (0:I) 1):=by
      rw [closure_Ioo (by norm_num : (0:I)≠1)];norm_num
    have hCL:Γ t∈closure Rs.reg:=by
      by_cases ht:0<t
      · exact subset_closure (hInside t ht).1
      · have he:t=0:=Subtype.ext (le_antisymm (not_lt.mp ht) t.2.1)
        rw [he]
        exact closure_mono (show Γ '' Ioo (0:I) 1⊆Rs.reg from by
          rintro _ ⟨t,ht,rfl⟩;exact (hInside t ht.1).1)
          (image_closure_subset_closure_image Γ.continuous ⟨0,hCL0,rfl⟩)
    have hCL':Λ t∈closure Rt.reg:=by
      by_cases ht:0<t
      · exact subset_closure ((hMatch t) ▸ (hInside t ht).2)
      · have he:t=0:=Subtype.ext (le_antisymm (not_lt.mp ht) t.2.1)
        rw [he]
        exact closure_mono (show Λ '' Ioo (0:I) 1⊆Rt.reg from by
          rintro _ ⟨t,ht,rfl⟩;exact (hMatch t) ▸ (hInside t ht.1).2)
          (image_closure_subset_closure_image Λ.continuous ⟨0,hCL0,rfl⟩)
    exact ⟨hCL,hCL',hGUpper t,by rw [←hMatch,greenPotential_iterate d hd];exact mul_le_mul_of_nonneg_left (hGUpper t) hD.le⟩
  · intro t ht
    exact ⟨hGPos t ht,by rw [←hMatch,greenPotential_iterate d hd];exact mul_pos hD (hGPos t ht)⟩

end GeneralMultibrot.ActualDLReferenceRayArm
