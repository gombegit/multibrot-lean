/-
Jordan loop of an actual landed ray pair truncated by an equipotential.
This gives local preconnected approach regions at the marked landing,
without assuming continuity of other rays or local connectivity of K.
-/
module
public import GeneralMultibrot.ActualDynamicalRaySectors
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Approach
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.PrimitiveHullInversion
open TauCeti
open Classical
namespace GeneralMultibrot.ActualSectorJordanApproach
set_option maxHeartbeats 1500000

noncomputable def capLoop {d : ℕ} (hd : 2≤d) (c : ℂ) (A B H : ℝ) (q : ℂ) (t : ℝ) : ℂ :=
  if t≤1 then completedRay hd c A q (H*t)
  else if t≤2 then physicalStrip hd c (H,A+(t-1)*(B-A))
  else completedRay hd c B q (H*(3-t))

theorem capLoop_continuous {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    Continuous (capLoop hd c A B H q) := by
  let f := fun t : ℝ=>completedRay hd c A q (H*t)
  let g := fun t : ℝ=>physicalStrip hd c (H,A+(t-1)*(B-A))
  let h := fun t : ℝ=>completedRay hd c B q (H*(3-t))
  have hf : Continuous f := (completedRay_continuous hd hc hlandA).comp (by fun_prop)
  have hh : Continuous h := (completedRay_continuous hd hc hlandB).comp (by fun_prop)
  have hg : Continuous g := (continuousOn_physicalStrip hd hc).comp_continuous (by fun_prop)
    (fun _ => hH)
  have hgh : Continuous ((Iic (2:ℝ)).piecewise g h) := by
    refine hg.piecewise ?_ hh
    intro t ht
    have he : t=2 := by simpa using ht
    subst t
    dsimp [g,h,completedRay,extendLanding]
    have h1 : H*(3-2)=H := by ring
    have h2 : A+(2-1)*(B-A)=B := by ring
    rw [h1,h2,ite_eq_left hH]
  have hfg : Continuous ((Iic (1:ℝ)).piecewise f ((Iic (2:ℝ)).piecewise g h)) := by
    refine hf.piecewise ?_ hgh
    intro t ht
    have he : t=1 := by simpa using ht
    subst t
    simp only [Set.piecewise,ite_eq_left (show (1:ℝ)∈Iic 2 by norm_num)]
    dsimp [f,g,completedRay,extendLanding]
    simp [hH]
  exact hfg

theorem capLoop_injective_Ico {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H) (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    InjOn (capLoop hd c A B H q) (Ico 0 3) := by
  have hAg := completedRay_green hd hc hlandA
  have hBg := completedRay_green hd hc hlandB
  suffices key : ∀ x∈Ico (0:ℝ) 3,∀ y∈Ico (0:ℝ) 3,x≤y →
      capLoop hd c A B H q x=capLoop hd c A B H q y → x=y by
    intro x hx y hy he
    rcases le_total x y with h|h
    · exact key x hx y hy h he
    · exact (key y hy x hx h he.symm).symm
  intro x hx y hy hxy he
  by_cases hx1 : x≤1
  · by_cases hy1 : y≤1
    · rw [capLoop,capLoop,ite_eq_left hx1,ite_eq_left hy1] at he
      have eg := congrArg (greenPotential d c) he
      rw [hAg _ (mul_nonneg hH.le hx.1),hAg _ (mul_nonneg hH.le hy.1)] at eg
      exact mul_left_cancel₀ hH.ne' eg
    · by_cases hy2 : y≤2
      · rw [capLoop,capLoop,ite_eq_left hx1,ite_eq_right hy1,ite_eq_left hy2] at he
        have eg := congrArg (greenPotential d c) he
        rw [hAg _ (mul_nonneg hH.le hx.1),physicalStrip_green hd hc hH] at eg
        have hx' : x=1 := by
          have ee : H*x=H*1 := by simpa using eg
          exact mul_left_cancel₀ hH.ne' ee
        subst x
        rw [completedRay,extendLanding,mul_one,ite_eq_left hH] at he
        obtain ⟨_,j,hj⟩ := (physicalStrip_fibers hd hc (q:=(H,A)) hH (q':=(H,A+(y-1)*(B-A))) hH).mp he
        have hyA : A<A+(y-1)*(B-A) := by linarith [mul_pos (sub_pos.mpr (lt_of_not_ge hy1)) (sub_pos.mpr hAB)]
        have hyB : A+(y-1)*(B-A)≤B := by nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr hAB.le)]
        exact (no_integer_turn hyA (hyB.trans_lt hB1) j hj).elim
      · rw [capLoop,capLoop,ite_eq_left hx1,ite_eq_right hy1,ite_eq_right hy2] at he
        have hyt : 0<H*(3-y) := mul_pos hH (sub_pos.mpr hy.2)
        have eg := congrArg (greenPotential d c) he
        rw [hAg _ (mul_nonneg hH.le hx.1),hBg _ hyt.le] at eg
        have hxt : 0<H*x := eg.symm ▸ hyt
        rw [completedRay,extendLanding,ite_eq_left hxt,completedRay,extendLanding,ite_eq_left hyt] at he
        obtain ⟨_,j,hj⟩ := (physicalStrip_fibers hd hc hxt hyt).mp he
        exact (no_integer_turn hAB hB1 j hj).elim
  · have hy1 : ¬ y≤1 := fun h => hx1 (hxy.trans h)
    by_cases hx2 : x≤2
    · by_cases hy2 : y≤2
      · rw [capLoop,capLoop,ite_eq_right hx1,ite_eq_right hy1,ite_eq_left hx2,ite_eq_left hy2] at he
        obtain ⟨_,j,hj⟩ := (physicalStrip_fibers hd hc hH hH).mp he
        change A+(y-1)*(B-A)=A+(x-1)*(B-A)+(j:ℝ) at hj
        have hxA : A<A+(x-1)*(B-A) := by linarith [mul_pos (sub_pos.mpr (lt_of_not_ge hx1)) (sub_pos.mpr hAB)]
        have hyB : A+(y-1)*(B-A)≤B := by nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr hAB.le)]
        by_cases hxy' : x=y
        · exact hxy'
        · have hlt : x<y := lt_of_le_of_ne hxy hxy'
          have hθ : A+(x-1)*(B-A)<A+(y-1)*(B-A) := by nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hAB)]
          exact (no_integer_turn hθ (by linarith) j hj).elim
      · rw [capLoop,capLoop,ite_eq_right hx1,ite_eq_right hy1,ite_eq_left hx2,ite_eq_right hy2] at he
        have eg := congrArg (greenPotential d c) he
        rw [physicalStrip_green hd hc hH,hBg _ (mul_nonneg hH.le (sub_nonneg.mpr hy.2.le))] at eg
        have heq : H*1=H*(3-y) := by simpa using eg
        have hyEq := mul_left_cancel₀ hH.ne' heq
        exact (hy2 (by linarith)).elim
    · have hy2 : ¬ y≤2 := fun h=>hx2 (hxy.trans h)
      rw [capLoop,capLoop,ite_eq_right hx1,ite_eq_right hy1,ite_eq_right hx2,ite_eq_right hy2] at he
      have eg := congrArg (greenPotential d c) he
      rw [hBg _ (mul_nonneg hH.le (sub_nonneg.mpr hx.2.le)),
        hBg _ (mul_nonneg hH.le (sub_nonneg.mpr hy.2.le))] at eg
      have heq := mul_left_cancel₀ hH.ne' eg
      linarith

noncomputable def capJordan {d : ℕ} (hd : 2≤d) (c : ℂ) (A B H : ℝ) (q : ℂ) : Set ℂ :=
  capLoop hd c A B H q '' Icc 0 3

theorem capJordan_curve {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H) (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    IsJordanCurve (capJordan hd c A B H q) := by
  refine isJordanCurve_image_Icc (by norm_num : (0:ℝ)<3)
    (capLoop_continuous hd hc hH hlandA hlandB).continuousOn ?_
    (capLoop_injective_Ico hd hc hH hAB hB1 hlandA hlandB)
  norm_num [capLoop,completedRay,extendLanding]

/-- The closed Jordan loop is exactly the two truncated rays and the
    actual cap arc. -/
theorem capJordan_eq_three_arcs {d : ℕ} (hd : 2≤d) (c : ℂ) {A B H : ℝ} {q : ℂ}
    (hH : 0<H) (hAB : A<B) :
    capJordan hd c A B H q =
      (completedRay hd c A q '' Icc 0 H ∪
       physicalStrip hd c '' ({H} ×ˢ Icc A B)) ∪ completedRay hd c B q '' Icc 0 H := by
  ext z; constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases ht1 : t≤1
    · rw [capLoop,ite_eq_left ht1]
      exact Or.inl (Or.inl ⟨H*t,⟨mul_nonneg hH.le ht.1,by nlinarith⟩,rfl⟩)
    · by_cases ht2 : t≤2
      · rw [capLoop,ite_eq_right ht1,ite_eq_left ht2]
        exact Or.inl (Or.inr ⟨(H,A+(t-1)*(B-A)),⟨rfl,⟨by linarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge ht1)) (sub_nonneg.mpr hAB.le)],
          by nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (sub_nonneg.mpr hAB.le)]⟩⟩,rfl⟩)
      · rw [capLoop,ite_eq_right ht1,ite_eq_right ht2]
        exact Or.inr ⟨H*(3-t),⟨mul_nonneg hH.le (sub_nonneg.mpr ht.2),by nlinarith [le_of_not_ge ht2]⟩,rfl⟩
  · rintro ((⟨u,hu,rfl⟩|⟨⟨v,θ⟩,⟨hv,hθ⟩,rfl⟩)|⟨u,hu,rfl⟩)
    · have hs : u/H≤1 := (div_le_one hH).mpr hu.2
      refine ⟨u/H,⟨div_nonneg hu.1 hH.le,hs.trans (by norm_num)⟩,?_⟩
      rw [capLoop,ite_eq_left hs,show H*(u/H)=u by field_simp]
    · change v=H at hv
      subst v
      let t := 1+(θ-A)/(B-A)
      have hD : 0<B-A := sub_pos.mpr hAB
      have ht1 : 1≤t := by dsimp [t]; linarith [div_nonneg (sub_nonneg.mpr hθ.1) hD.le]
      have hθ2 : θ≤B := hθ.2
      have hfrac : (θ-A)/(B-A)≤1 := (div_le_one hD).mpr (by linarith)
      have ht2 : t≤2 := by dsimp [t]; linarith
      refine ⟨t,⟨by linarith,by linarith⟩,?_⟩
      by_cases ht : t≤1
      · have ht' : t=1 := le_antisymm ht ht1
        have hθ' : θ=A := by dsimp [t] at ht'; field_simp at ht'; linarith
        rw [capLoop,ite_eq_left ht,ht',mul_one,completedRay,extendLanding,ite_eq_left hH,hθ']
      · rw [capLoop,ite_eq_right ht,ite_eq_left ht2]
        have hθ' : A+(t-1)*(B-A)=θ := by dsimp [t]; field_simp; ring
        rw [hθ']
    · let t := 3-u/H
      have ht2 : 2≤t := by dsimp [t]; linarith [(div_le_one hH).mpr hu.2]
      have ht3 : t≤3 := by dsimp [t]; linarith [div_nonneg hu.1 hH.le]
      have ht1 : ¬ t≤1 := by linarith
      refine ⟨t,⟨by linarith,ht3⟩,?_⟩
      by_cases ht : t≤2
      · have ht' : t=2 := le_antisymm ht ht2
        have hu' : u=H := by dsimp [t] at ht'; field_simp at ht'; linarith
        rw [capLoop,ite_eq_right ht1,ite_eq_left ht,ht',hu',completedRay,extendLanding,ite_eq_left hH,
          show A+(2-1)*(B-A)=B by ring]
      · rw [capLoop,ite_eq_right ht1,ite_eq_right ht,
          show H*(3-t)=u by dsimp [t]; field_simp; ring]

/-- The true sector below a positive potential is exactly a bounded Jordan
    domain, because its frontier is contained in the actual Jordan loop
    and it misses that loop. -/
theorem actual_truncated_sector_jordan_domain {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H) (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    IsJordanDomain (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)) ∩ {z : ℂ | greenPotential d c z<H}) := by
  let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W := connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  let S := U∩{z : ℂ | greenPotential d c z<H}
  let J := capJordan hd c A B H q
  have hJ := capJordan_curve hd hc hH hAB hB1 hlandA hlandB
  have hJformula := capJordan_eq_three_arcs hd c (q:=q) hH hAB
  have hLine := actual_closed_pair_line hd hc hlandA hlandB
  have hgc : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  obtain ⟨hUo,hWo,hDis,_,hEU,hHW⟩ :=
    dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
  have hSo : IsOpen S := hUo.inter (isOpen_lt hgc continuous_const)
  have hSp : IsPreconnected S := actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hlandA hlandB
  have hSb : Bornology.IsBounded S :=
    (GeneralMultibrot.ExteriorCovering.isCompact_greenSet hd c (I:=Icc 0 H) isCompact_Icc).isBounded.subset
      (fun z hz=>⟨greenPotential_nonneg d hd c z,hz.2.le⟩)
  have hAg := completedRay_green hd hc hlandA
  have hBg := completedRay_green hd hc hlandB
  have hSJ : S⊆Jᶜ := by
    intro z hz hzJ
    change z∈capJordan hd c A B H q at hzJ
    rw [hJformula] at hzJ
    rcases hzJ with (hA|⟨⟨v,θ⟩,⟨hv,hθ⟩,rfl⟩)|hB
    · exact connectedComponentIn_subset _ _ hz.1 (Or.inl (image_mono Icc_subset_Ici_self hA))
    · change v=H at hv; subst v
      have h1 := hz.2
      change greenPotential d c (physicalStrip hd c (H,θ))<H at h1
      rw [physicalStrip_green hd hc hH] at h1
      exact (lt_irrefl H) h1
    · exact connectedComponentIn_subset _ _ hz.1 (Or.inr (image_mono Icc_subset_Ici_self hB))
  have hFJ : frontier S⊆J := by
    intro z hz
    have hzUcl : z∈closure U := closure_mono inter_subset_left hz.1
    have hSsub : S⊆{z : ℂ | greenPotential d c z≤H} := by
      intro z hz
      exact show greenPotential d c z≤H from hz.2.le
    have hzH : greenPotential d c z≤H := closure_minimal hSsub
      (isClosed_le hgc continuous_const) hz.1
    by_cases hzU : z∈U
    · have he : greenPotential d c z=H := eq_of_le_of_not_lt hzH (fun h => hz.2 (hSo.interior_eq.symm ▸ ⟨hzU,h⟩))
      have hgpos : 0<greenPotential d c z := he.symm ▸ hH
      have hzG : z∉G := connectedComponentIn_subset _ _ hzU
      rcases exterior_point_on_one_side hd hc hAB hB1 hlandA hlandB hgpos hzG with hE|hE
      · obtain ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩ := hE
        rw [physicalStrip_green hd hc ht] at he
        change t=H at he
        subst t
        change physicalStrip hd c (H,θ)∈capJordan hd c A B H q
        rw [hJformula]
        exact Or.inl (Or.inr ⟨(H,θ),⟨rfl,⟨hθ.1.le,hθ.2.le⟩⟩,rfl⟩)
      · exact (Set.disjoint_left.mp hDis hzU (hHW hE)).elim
    · have hzG := (CutTopology.closure_comp hLine.1 _ hzUcl).resolve_left hzU
      change z∈capJordan hd c A B H q
      rw [hJformula]
      rcases hzG with h|h
      · obtain ⟨u,hu,rfl⟩ := h
        rw [hAg u hu] at hzH
        exact Or.inl (Or.inl ⟨u,⟨hu,hzH⟩,rfl⟩)
      · obtain ⟨u,hu,rfl⟩ := h
        rw [hBg u hu] at hzH
        exact Or.inr ⟨u,⟨hu,hzH⟩,rfl⟩
  let p := physicalStrip hd c (H/2,(A+B)/2)
  have hpS : p∈S := by
    refine ⟨hEU ⟨(H/2,(A+B)/2),⟨half_pos hH,⟨by linarith,by linarith⟩⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (H/2,(A+B)/2))<H
    rw [physicalStrip_green hd hc (half_pos hH)]
    exact half_lt_self hH
  have hSc : S=connectedComponentIn Jᶜ p :=
    subset_antisymm (hSp.subset_connectedComponentIn hpS hSJ)
      (TauCeti.connectedComponentIn_subset_of_frontier_subset hpS hFJ)
  have hpJ : p∈Jᶜ := hSJ hpS
  have hSfill : S⊆TauCeti.filledHull J \ J := by
    intro z hz
    refine ⟨?_,hSJ hz⟩
    rw [TauCeti.mem_filledHull_iff]
    have hzcomp : z∈connectedComponentIn Jᶜ p := by rw [← hSc]; exact hz
    have hEq := connectedComponentIn_eq hzcomp
    rwa [← hEq,← hSc]
  have hJdom := hJ.isJordanDomain_filledHull_sdiff
  have hfillS : TauCeti.filledHull J \ J ⊆ S := by
    rw [hSc]
    exact hJdom.isConnected.isPreconnected.subset_connectedComponentIn (hSfill hpS) (sdiff_subset_compl _ _)
  have he : S=TauCeti.filledHull J \ J := subset_antisymm hSfill hfillS
  change IsJordanDomain S
  rw [he]
  exact hJdom

/-- Local preconnected approach at the actual landing point, as needed
    for the shortest-sector inverse branch contradiction. -/
theorem actual_sector_local_approach {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    {r : ℝ} (hr : 0<r) :
    let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
    ∃ δ>0,∃ P⊆U∩ball q r,IsPreconnected P ∧ U∩ball q δ⊆P := by
  dsimp only
  let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
    (physicalStrip hd c (1,(A+B)/2))
  let S := U∩{z : ℂ | greenPotential d c z<1}
  have hJ : IsJordanDomain S := actual_truncated_sector_jordan_domain hd hc one_pos hAB hB1 hlandA hlandB
  obtain ⟨η,hη,P,hP,hPc,hPcover⟩ := hJ.exists_isPreconnected_inter_ball_subset (a:=q) hr
  have h0 : greenPotential d c q=0 := by
    simpa [completedRay,extendLanding] using completedRay_green hd hc hlandA 0 le_rfl
  have hgc : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (hgc.continuousAt (Iio_mem_nhds (show greenPotential d c q<1 by rw [h0]; norm_num)))
  refine ⟨min δ η,lt_min hδ hη,P,?_,hPc,?_⟩
  · exact hP.trans (fun z hz=>⟨hz.1.1,hz.2⟩)
  · intro z hz
    exact hPcover ⟨⟨hz.1,hδsub (ball_subset_ball (min_le_left _ _) hz.2)⟩,
      ball_subset_ball (min_le_right _ _) hz.2⟩


/-- The genuine sector has connected local neighborhood traces at its landing point. -/
theorem actual_sector_isPreconnectedApproachAt {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    TauCeti.IsPreconnectedApproachAt
      (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
        (physicalStrip hd c (1,(A+B)/2))) q := by
  rw [TauCeti.isPreconnectedApproachAt_def]
  intro s hs
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨δ,hδ,P,hP,hPc,htrace⟩ := actual_sector_local_approach hd hc hAB hB1 hlandA hlandB hr
  let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
    (physicalStrip hd c (1,(A+B)/2))
  let t := P ∪ ball q (min δ r)
  have ht : t∈𝓝 q := Filter.mem_of_superset (Metric.ball_mem_nhds q (lt_min hδ hr)) subset_union_right
  refine ⟨t,ht,?_,?_⟩
  · exact union_subset (fun z hz=>hrs (hP hz).2) (fun z hz=>hrs (ball_subset_ball (min_le_right _ _) hz))
  · change IsPreconnected (U∩t)
    have he : U∩t=P := by
      ext z
      constructor
      · rintro ⟨hz, hzP|hzBall⟩
        · exact hzP
        · exact htrace ⟨hz,ball_subset_ball (min_le_left _ _) hzBall⟩
      · exact fun hz=>⟨(hP hz).1,Or.inl hz⟩
    rwa [he]

end GeneralMultibrot.ActualSectorJordanApproach
