/-
A genuine open ray-sector inclusion forces angular interval inclusion
up to one integer turn. Equal widths force the same physical cut and
same component. This permits exact maximal removed-sector selection
by depth, even when infinitely many return sectors are deleted.
-/
module
public import GeneralMultibrot.ActualDLDisjointAttachmentSectors
public import GeneralMultibrot.ActualInverseSectorExact
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualInverseSectorExact GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualDLPhysicalSectorWidth
set_option maxHeartbeats 1200000

/-- A real interval lying in the union of disjoint integer shifts
of an interval of length <1 lies in a single such shift. -/
theorem real_interval_inside_one_turn {A B P Q:ℝ}(hAB:A<B)(hB1:B<A+1)(hPQ:P<Q)
    (hCover:∀x∈Ioo P Q,∃j:ℤ,x∈Ioo (A+j) (B+j)):
    ∃j:ℤ,A+j≤P∧Q≤B+j:=by
  let x:ℝ:=(P+Q)/2
  have hx:x∈Ioo P Q:=⟨by dsimp[x];linarith,by dsimp[x];linarith⟩
  obtain ⟨j,hj⟩:=hCover x hx
  have hNoA:¬∃k:ℤ,(A+(j:ℝ))∈Ioo (A+k) (B+k):=by
    rintro ⟨k,hk⟩
    have hkj:(k:ℝ)<j:=by linarith[hk.1]
    have hZ:k<j:=by exact_mod_cast hkj
    have hZ':(k:ℝ)+1≤j:=by exact_mod_cast (show k+1≤j by omega)
    linarith[hk.2]
  have hNoB:¬∃k:ℤ,(B+(j:ℝ))∈Ioo (A+k) (B+k):=by
    rintro ⟨k,hk⟩
    have hjk:(j:ℝ)<k:=by linarith[hk.2]
    have hZ:j<k:=by exact_mod_cast hjk
    have hZ':(j:ℝ)+1≤k:=by exact_mod_cast (show j+1≤k by omega)
    linarith[hk.1]
  refine ⟨j,?_,?_⟩
  · by_contra! h
    exact hNoA (hCover _ ⟨h,hj.1.trans hx.2⟩)
  · by_contra! h
    exact hNoB (hCover _ ⟨hx.1.trans hj.2,h⟩)

/-- Literal strict size of a proper nested physical ray sector.
Both ray limits and actual positive-height exterior samples are used. -/
theorem actual_nested_sector_angular_width {d:ℕ}(hd:2≤d){c x y:ℂ}(hc:c∈multibrotSet d)
    {A B P Q:ℝ}(hAB:A<B)(hB1:B<A+1)(hPQ:P<Q)(hQ1:Q<P+1)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)
    (hP:P∈landingAngles d hd c y)(hQ:Q∈landingAngles d hd c y)
    (hNested:inside hd c y P Q⊆inside hd c x A B):
    Q-P≤B-A∧(Q-P=B-A→inside hd c y P Q=inside hd c x A B):=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hB
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 y):=by simp only[physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 y):=by simp only[physicalStrip_eq_angle_ray];exact hQ
  have hCover:∀t∈Ioo P Q,∃j:ℤ,t∈Ioo (A+j) (B+j):=by
    intro t ht
    have he:0<greenPotential d c (physicalStrip hd c (1,t)):=by rw[physicalStrip_green hd hc one_pos];norm_num
    have h0:physicalStrip hd c (1,t)∈inside hd c y P Q:=
      (exterior_mem_sector_iff hd hc hPQ hQ1 hPL hQL he).2 ⟨(1,t),⟨one_pos,ht⟩,rfl⟩
    obtain ⟨⟨s,u⟩,⟨hs,hu⟩,hEq⟩:=(exterior_mem_sector_iff hd hc hAB hB1 hAL hBL he).1 (hNested h0)
    obtain ⟨j,hj⟩:=((physicalStrip_fibers hd hc one_pos hs).1 hEq.symm).2
    refine ⟨-j,?_⟩
    change u=t+(j:ℝ) at hj
    push_cast
    exact ⟨by linarith[hu.1],by linarith[hu.2]⟩
  obtain ⟨j,hPj,hQj⟩:=real_interval_inside_one_turn hAB hB1 hPQ hCover
  refine ⟨by linarith,?_⟩
  intro hEq
  have hPA:P=A+(j:ℝ):=by linarith
  have hQB:Q=B+(j:ℝ):=by linarith
  have hyx:y=x:=by
    have hA':P∈landingAngles d hd c x:=hPA.symm ▸ landingAngles_add_int hA j
    exact tendsto_nhds_unique hP hA'
  subst y
  rw[hPA,hQB]
  change gapSector hd c x (A+j) (B+j)=gapSector hd c x A B
  exact gapSector_int_shift hd c x A B j

end GeneralMultibrot.ActualDLPhysicalSectorWidth
