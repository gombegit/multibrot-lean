/-
Private general-degree Multibrot.
Actual pair of truncated dynamical rays forms a simple crosscut of
its true old Jordan host. Both intersections with genuine ray-pair
sectors are genuine Jordan domains.
-/
module
public import GeneralMultibrot.ActualJordanCrosscutCells
public import GeneralMultibrot.ActualSingleCellRefinement
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualFixedSectorComplements

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualStarCellIntersection
open GeneralMultibrot.ActualStarCellRefinement GeneralMultibrot.ActualSingleCellRefinement
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualJordanCrosscutCells
open GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
noncomputable section
namespace GeneralMultibrot.ActualStarCrosscutJordan
set_option maxHeartbeats 2200000

def crossLoop {d:ℕ} (hd:2≤d) (c b:ℂ) (A B H:ℝ) (t:ℝ):ℂ :=
  if t≤1/2 then completedRay hd c A b (H*(1-2*t))
  else completedRay hd c B b (H*(2*t-1))

/-- The two truncated actual rays are a simple crosscut from the
A cap point to the B cap point. -/
theorem actual_truncated_pair_path {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H) (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b)) :
    ∃ γ:Path (physicalStrip hd c (H,A)) (physicalStrip hd c (H,B)),
      Injective γ∧range γ=completedRay hd c A b '' Icc 0 H∪completedRay hd c B b '' Icc 0 H := by
  let f:=fun t:ℝ=>completedRay hd c A b (H*(1-2*t))
  let g:=fun t:ℝ=>completedRay hd c B b (H*(2*t-1))
  let φ:=crossLoop hd c b A B H
  have hf:Continuous f:=(completedRay_continuous hd hc hA).comp (by fun_prop)
  have hg:Continuous g:=(completedRay_continuous hd hc hB).comp (by fun_prop)
  have hφ:Continuous φ:=by
    change Continuous ((Iic (1/2:ℝ)).piecewise f g)
    refine hf.piecewise ?_ hg
    intro t ht
    have e:t=1/2:=by simpa using ht
    subst t
    norm_num [f,g,completedRay,extendLanding]
  have h0:φ 0=physicalStrip hd c (H,A):=by simp [φ,crossLoop,completedRay,extendLanding,hH]
  have h1:φ 1=physicalStrip hd c (H,B):=by norm_num [φ,crossLoop,completedRay,extendLanding,hH]
  let γ:Path (physicalStrip hd c (H,A)) (physicalStrip hd c (H,B)):=
    ⟨⟨fun t=>φ (t:ℝ),hφ.comp continuous_subtype_val⟩,h0,h1⟩
  have hAg:=completedRay_green hd hc hA
  have hBg:=completedRay_green hd hc hB
  have hInject:InjOn φ (Icc 0 1):=by
    have hCase(x y:ℝ) (hx:x∈Icc 0 1) (hy:y∈Icc 0 1) (hxy:x≤y) (h:φ x=φ y):x=y:=by
      by_cases hx1:x≤1/2
      · by_cases hy1:y≤1/2
        · rw [show φ x=f x from if_pos hx1,show φ y=f y from if_pos hy1] at h
          have e:=congrArg (greenPotential d c) h
          change greenPotential d c (completedRay hd c A b (H*(1-2*x)))=
            greenPotential d c (completedRay hd c A b (H*(1-2*y))) at e
          rw [hAg _ (mul_nonneg hH.le (by linarith)),hAg _ (mul_nonneg hH.le (by linarith))] at e
          linarith [mul_left_cancel₀ hH.ne' e]
        · rw [show φ x=f x from if_pos hx1,show φ y=g y from if_neg hy1] at h
          have hyPos:0<H*(2*y-1):=mul_pos hH (by linarith)
          have e:=congrArg (greenPotential d c) h
          change greenPotential d c (completedRay hd c A b (H*(1-2*x)))=
            greenPotential d c (completedRay hd c B b (H*(2*y-1))) at e
          rw [hAg _ (mul_nonneg hH.le (by linarith)),hBg _ hyPos.le] at e
          have hxPos:0<H*(1-2*x):=e.symm ▸ hyPos
          change completedRay hd c A b (H*(1-2*x))=completedRay hd c B b (H*(2*y-1)) at h
          rw [completedRay,extendLanding,if_pos hxPos,completedRay,extendLanding,if_pos hyPos] at h
          obtain ⟨_,j,hj⟩:=(physicalStrip_fibers hd hc hxPos hyPos).mp h
          exact (no_integer_turn hAB hB1 j hj).elim
      · have hy1:¬y≤1/2:=fun he=>hx1 (hxy.trans he)
        rw [show φ x=g x from if_neg hx1,show φ y=g y from if_neg hy1] at h
        have e:=congrArg (greenPotential d c) h
        change greenPotential d c (completedRay hd c B b (H*(2*x-1)))=
          greenPotential d c (completedRay hd c B b (H*(2*y-1))) at e
        rw [hBg _ (mul_nonneg hH.le (by linarith)),hBg _ (mul_nonneg hH.le (by linarith))] at e
        linarith [mul_left_cancel₀ hH.ne' e]
    intro x hx y hy e
    rcases le_total x y with h|h
    · exact hCase x y hx hy h e
    · exact (hCase y x hy hx h e.symm).symm
  refine ⟨γ,fun x y h=>Subtype.ext (hInject x.2 y.2 h),?_⟩
  ext z;constructor
  · rintro ⟨t,rfl⟩
    by_cases h:(t:ℝ)≤1/2
    · refine Or.inl ⟨H*(1-2*(t:ℝ)),⟨mul_nonneg hH.le (by linarith),
        by nlinarith [mul_nonneg hH.le t.2.1]⟩,?_⟩
      exact (show φ t=f t from if_pos h).symm
    · refine Or.inr ⟨H*(2*(t:ℝ)-1),⟨mul_nonneg hH.le (by linarith),
        by nlinarith [mul_nonneg hH.le (sub_nonneg.mpr t.2.2)]⟩,?_⟩
      exact (show φ t=g t from if_neg h).symm
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · let x:ℝ:=(1-t/H)/2
      have h0:0≤t/H:=div_nonneg ht.1 hH.le
      have h1:t/H≤1:=(div_le_one hH).mpr ht.2
      let x':I:=⟨x,⟨by dsimp [x];linarith,by dsimp [x];linarith⟩⟩
      refine ⟨x',?_⟩
      change φ x=completedRay hd c A b t
      rw [show φ x=f x from if_pos (by dsimp [x];linarith)]
      change completedRay hd c A b (H*(1-2*x))=completedRay hd c A b t
      congr 1
      dsimp [x]
      field_simp [hH.ne']
      <;> ring
    · by_cases h:t=0
      · subst t
        let x':I:=⟨1/2,by norm_num⟩
        exact ⟨x',by change φ (1/2)=completedRay hd c B b 0;norm_num [φ,crossLoop,completedRay,extendLanding]⟩
      · let x:ℝ:=(1+t/H)/2
        have ht0:0<t:=lt_of_le_of_ne ht.1 (Ne.symm h)
        have h0:0<t/H:=div_pos ht0 hH
        have h1:t/H≤1:=(div_le_one hH).mpr ht.2
        let x':I:=⟨x,⟨by dsimp [x];linarith,by dsimp [x];linarith⟩⟩
        refine ⟨x',?_⟩
        change φ x=completedRay hd c B b t
        rw [show φ x=g x from if_neg (by dsimp [x];linarith)]
        change completedRay hd c B b (H*(2*x-1))=completedRay hd c B b t
        congr 1
        dsimp [x]
        field_simp [hH.ne']
        <;> ring

/-- Actual component after cutting by just a ray pair and the upper
equipotential is its truncated physical angular sector. -/
theorem actual_pair_component_below {d:ℕ} (hd:2≤d) {c b z:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H) (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b))
    (hz:z∈sectorBelow hd c A B H b) :
    connectedComponentIn (cut hd c b A B∪outer d c H)ᶜ z=sectorBelow hd c A B H b := by
  let S:=sectorBelow hd c A B H b
  let G:=cut hd c b A B
  let U:=inside hd c b A B
  let T:=G∪outer d c H
  let V:=connectedComponentIn Tᶜ z
  have hSub:S⊆Tᶜ:=by
    rintro w ⟨hwU,hwH⟩ (h|h)
    · exact connectedComponentIn_subset _ _ hwU h
    · exact not_le_of_gt hwH (show H≤greenPotential d c w from h)
  have hVU:V⊆U:=by
    have he:U=connectedComponentIn Gᶜ z:=connectedComponentIn_eq hz.1
    rw [he]
    exact connectedComponentIn_mono _ (compl_subset_compl.mpr subset_union_left)
  have hVH:V⊆{w|greenPotential d c w<H}:=by
    intro w hw
    change greenPotential d c w<H
    by_contra! h
    exact connectedComponentIn_subset _ _ hw (Or.inr (show w∈outer d c H from h))
  exact subset_antisymm (fun w hw=>⟨hVU hw,hVH hw⟩)
    ((actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hA hB).subset_connectedComponentIn hz hSub)

/-- Intersection of a genuine old-star cell with either side of an
actual new ray pair is preconnected; this follows from the real
two-cut component theorem with connected unbounded intersection at
the upper equipotential. -/
theorem actual_old_host_pair_inter_preconnected {d:ℕ} (hd:2≤d) {c b a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H)
    {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hbX:b∉X) {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b) :
    IsPreconnected (cell d hd c X H a∩inside hd c b A B) := by
  let Ω:=cell d hd c X H a
  let U:=inside hd c b A B
  let S:=truncatedCuts d hd c X H
  let G:=cut hd c b A B
  let T:=G∪outer d c H
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hT:IsClosed T:=(actual_closed_pair_line hd hc hAL hBL).1.union (outer_isClosed hd c H)
  have hS:IsClosed S:=(truncatedCuts_closed_connected hd hc hX hOld hH).1
  have hDis:Disjoint (oldCuts d hd c X) G:=by
    apply disjoint_left.2
    intro z hz hzG
    obtain ⟨x,hx,hzx⟩:=mem_iUnion₂.1 hz
    have hGsub:G⊆star d hd c b:=union_subset (ray_sub_star hd hA) (ray_sub_star hd hB)
    exact disjoint_left.1 (star_disjoint hd hc (show x≠b from fun e=>hbX (e ▸ hx))) hzx (hGsub hzG)
  have hST:S∩T=outer d c H:=by
    change (oldCuts d hd c X∪outer d c H)∩(G∪outer d c H)=outer d c H
    rw [←inter_union_distrib_right,disjoint_iff_inter_eq_empty.1 hDis,empty_union]
  have hΩH:Ω⊆{z|greenPotential d c z<H}:=by
    intro z hz
    change greenPotential d c z<H
    by_contra! h
    exact connectedComponentIn_subset _ _ hz (Or.inr (show z∈outer d c H from h))
  rcases (Ω∩U).eq_empty_or_nonempty with h|⟨z,hz⟩
  · rw [show cell d hd c X H a∩inside hd c b A B=∅ from h]
    exact isPreconnected_empty
  · have hzBelow:z∈sectorBelow hd c A B H b:=⟨hz.2,hΩH hz.1⟩
    have hCompS:Ω=connectedComponentIn Sᶜ z:=connectedComponentIn_eq hz.1
    have hCompT:=actual_pair_component_below hd hc hH hAB hB1 hAL hBL hzBelow
    have hEq:connectedComponentIn (S∪T)ᶜ z=Ω∩U:=by
      ext w
      rw [component_union_iff hS hT (by rw [hST];exact outer_preconnected hd hc hH)
        (by rw [hST];exact outer_unbounded hd hc hH),←hCompS,hCompT]
      change w∈Ω∧w∈U∧greenPotential d c w<H↔w∈Ω∩U
      exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,hΩH h.1⟩⟩
    change IsPreconnected (Ω∩U)
    rw [←hEq];exact isPreconnected_connectedComponentIn

/-- The true old Jordan host is split by its new ray-pair crosscut
into two true Jordan domains. In particular the genuine adjacent
sector child-cell intersection from exact star refinement remains
Jordan, at every finite level. -/
theorem actual_old_jordan_host_splits {d:ℕ} (hd:2≤d) {c b a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H)
    {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hbX:b∉X) (hbΩ:b∈cell d hd c X H a)
    (hJordan:TauCeti.IsJordanDomain (cell d hd c X H a))
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b) :
    TauCeti.IsJordanDomain (cell d hd c X H a∩sectorBelow hd c A B H b) ∧
      TauCeti.IsJordanDomain (cell d hd c X H a∩{z|z∈outside hd c b A B∧greenPotential d c z<H}) := by
  let Ω:=cell d hd c X H a
  let U:=inside hd c b A B
  let V:=outside hd c b A B
  let G:=cut hd c b A B
  let p:=physicalStrip hd c (H,A)
  let q:=physicalStrip hd c (H,B)
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨γ,hγ,hRange⟩:=actual_truncated_pair_path hd hc hH hAB hB1 hAL hBL
  have hΩH:Ω⊆{z|greenPotential d c z<H}:=by
    intro z hz
    change greenPotential d c z<H
    by_contra! h
    exact connectedComponentIn_subset _ _ hz (Or.inr (show z∈outer d c H from h))
  have hPh:(phases d hd c b).Nonempty:=⟨phaseAngle A,⟨norm_phaseAngle _,hA⟩⟩
  have hStar:star d hd c b∩{z|greenPotential d c z<H}⊆Ω:=by
    have e:=new_star_in_its_old_cell hd hc hbX hPh hH
    have he:Ω=cell d hd c X H b:=connectedComponentIn_eq hbΩ
    exact Eq.mpr (congrArg (fun T:Set ℂ=>star d hd c b∩{z|greenPotential d c z<H}⊆T) he) e
  have hAin:completedRay hd c A b '' Ico 0 H⊆Ω:=by
    rintro z ⟨t,ht,rfl⟩
    exact hStar ⟨ray_sub_star hd hA ⟨t,ht.1,rfl⟩,by
      change greenPotential d c (completedRay hd c A b t)<H
      rw [completedRay_green hd hc hAL _ ht.1];exact ht.2⟩
  have hBin:completedRay hd c B b '' Ico 0 H⊆Ω:=by
    rintro z ⟨t,ht,rfl⟩
    exact hStar ⟨ray_sub_star hd hB ⟨t,ht.1,rfl⟩,by
      change greenPotential d c (completedRay hd c B b t)<H
      rw [completedRay_green hd hc hBL _ ht.1];exact ht.2⟩
  have hHp:H∈closure (Ico 0 H):=by rw [closure_Ico hH.ne];exact right_mem_Icc.2 hH.le
  have hpCl:p∈closure Ω:=by
    have e:=closure_mono hAin (image_closure_subset_closure_image (completedRay_continuous hd hc hAL)
      (mem_image_of_mem (completedRay hd c A b) hHp))
    simpa [p,completedRay,extendLanding,hH] using e
  have hqCl:q∈closure Ω:=by
    have e:=closure_mono hBin (image_closure_subset_closure_image (completedRay_continuous hd hc hBL)
      (mem_image_of_mem (completedRay hd c B b) hHp))
    simpa [q,completedRay,extendLanding,hH] using e
  have hpNot:p∉Ω:=fun h=>by
    have e:=hΩH h
    change greenPotential d c (physicalStrip hd c (H,A))<H at e
    rw [physicalStrip_green hd hc hH] at e
    exact (lt_irrefl _) e
  have hqNot:q∉Ω:=fun h=>by
    have e:=hΩH h
    change greenPotential d c (physicalStrip hd c (H,B))<H at e
    rw [physicalStrip_green hd hc hH] at e
    exact (lt_irrefl _) e
  have hpF:p∈frontier Ω:=by rw [hJordan.isOpen.frontier_eq];exact ⟨hpCl,hpNot⟩
  have hqF:q∈frontier Ω:=by rw [hJordan.isOpen.frontier_eq];exact ⟨hqCl,hqNot⟩
  have hpq:p≠q:=by
    intro he
    obtain ⟨_,j,hj⟩:=(physicalStrip_fibers hd hc hH hH).mp he
    exact no_integer_turn hAB hB1 j hj
  have hγCl:range γ⊆closure Ω:=by
    rw [hRange]
    rintro z (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · rcases ht.2.lt_or_eq with h|h
      · exact subset_closure (hAin ⟨t,⟨ht.1,h⟩,rfl⟩)
      · subst t;simpa [p,completedRay,extendLanding,hH] using hpCl
    · rcases ht.2.lt_or_eq with h|h
      · exact subset_closure (hBin ⟨t,⟨ht.1,h⟩,rfl⟩)
      · subst t;simpa [q,completedRay,extendLanding,hH] using hqCl
  have hγF:range γ∩frontier Ω={p,q}:=by
    ext z;constructor
    · rintro ⟨hz,hzF⟩
      rw [hRange] at hz
      rw [hJordan.isOpen.frontier_eq] at hzF
      rcases hz with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · rcases ht.2.lt_or_eq with h|h
        · exact (hzF.2 (hAin ⟨t,⟨ht.1,h⟩,rfl⟩)).elim
        · subst t;exact Or.inl (by simp [p,completedRay,extendLanding,hH])
      · rcases ht.2.lt_or_eq with h|h
        · exact (hzF.2 (hBin ⟨t,⟨ht.1,h⟩,rfl⟩)).elim
        · subst t;exact Or.inr (by simp [q,completedRay,extendLanding,hH])
    · intro hz
      rcases mem_insert_iff.1 hz with rfl|h
      · exact ⟨⟨0,γ.source⟩,hpF⟩
      · have e:z=q:=h
        subst z
        exact ⟨⟨1,γ.target⟩,hqF⟩
  obtain ⟨hUo,hVo,hUV,hCover,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hPart:(Ω∩U)∪(Ω∩V)=Ω\range γ:=by
    rw [←inter_union_distrib_left]
    change Ω∩(U∪V)=_
    change U∪V=Gᶜ at hCover
    rw [hCover]
    ext z;constructor
    · rintro ⟨hz,hzG⟩
      refine ⟨hz,?_⟩
      intro h
      exact hzG (by
        rw [hRange] at h
        rcases h with ⟨t,ht,he⟩|⟨t,ht,he⟩
        · exact Or.inl ⟨t,ht.1,he⟩
        · exact Or.inr ⟨t,ht.1,he⟩)
    · rintro ⟨hz,hzR⟩
      refine ⟨hz,?_⟩
      intro hzG
      have hzg:=hΩH hz
      change greenPotential d c z<H at hzg
      change z∈actualClosedRay hd c A b∪actualClosedRay hd c B b at hzG
      apply hzR
      rw [hRange]
      rcases hzG with ⟨t,ht,he⟩|⟨t,ht,he⟩
      · rw [←he,completedRay_green hd hc hAL _ ht] at hzg
        exact Or.inl ⟨t,⟨ht,hzg.le⟩,he⟩
      · rw [←he,completedRay_green hd hc hBL _ ht] at hzg
        exact Or.inr ⟨t,⟨ht,hzg.le⟩,he⟩
  have hUc:=actual_old_host_pair_inter_preconnected (a:=a) hd hc hH hX hOld hbX hAB hB1 hA hB
  have hA1:A+1∈landingAngles d hd c b:=by simpa using landingAngles_add_int hA 1
  have hVc:=actual_old_host_pair_inter_preconnected (a:=a) hd hc hH hX hOld hbX hB1 (show A+1<B+1 by linarith) hB hA1
  rw [show inside hd c b B (A+1)=outside hd c b A B from opposite_sector_eq hd c b A B] at hVc
  have hJ:=jordan_crosscut_two_cells hJordan hpF hqF hpq γ hγ hγCl hγF
    (hJordan.isOpen.inter hUo) (hJordan.isOpen.inter hVo) hUc hVc
    (hUV.mono inter_subset_right inter_subset_right) hPart
  have hEqU:Ω∩U=Ω∩sectorBelow hd c A B H b:=by
    ext z;exact ⟨fun h=>⟨h.1,h.2,hΩH h.1⟩,fun h=>⟨h.1,h.2.1⟩⟩
  have hEqV:Ω∩V=Ω∩{z|z∈outside hd c b A B∧greenPotential d c z<H}:=by
    ext z;exact ⟨fun h=>⟨h.1,h.2,hΩH h.1⟩,fun h=>⟨h.1,h.2.1⟩⟩
  exact ⟨hEqU ▸ hJ.1,hEqV ▸ hJ.2⟩

end GeneralMultibrot.ActualStarCrosscutJordan
