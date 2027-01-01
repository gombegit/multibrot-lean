/- Exact filled-hull identification of the actual characteristic
truncated sector, and common winding sign ±1 at EVERY point
of that bounded Jordan side. These are direct variants of
existing checked geometric proofs, not additional assumptions. -/
module
public import GeneralMultibrot.ActualSectorJordanApproach
public import GeneralMultibrot.UnboundedJordanIndex
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PrimitiveExteriorSeparation GeneralMultibrot.PrimitiveHullInversion
open TauCeti Classical
namespace GeneralMultibrot.ActualSectorJordanApproach
set_option maxHeartbeats 2500000
theorem actual_truncated_sector_eq_cap_filledHull {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H) (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)) ∩ {z : ℂ | greenPotential d c z<H}) =
        TauCeti.filledHull (capJordan hd c A B H q) \ capJordan hd c A B H q := by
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
  exact he

end GeneralMultibrot.ActualSectorJordanApproach
namespace GeneralMultibrot.UnboundedJordanIndex
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.UnboundedOuterBoundaryGraph (wind_int)
open GeneralMultibrot.UnboundedPLYEnclosingLoop (jordan_disk_sides)
open GeneralMultibrot.UnboundedPLYNetLoop (exists_log_disk)
set_option maxHeartbeats 3500000
theorem actual_jordan_inner_wind_unit {J:ℝ→ℂ}
    (hJ:ContinuousOn J (Icc 0 1))(h01:J 0=J 1)(hi:InjOn J (Ico 0 1)):
    ∃ε:ℂ,(ε=1∨ε= -1)∧∀q∈TauCeti.filledHull (J '' Icc 0 1) \ (J '' Icc 0 1),wind J q=ε:=by
  have hC:=TauCeti.isJordanCurve_image_Icc one_pos hJ h01 hi
  obtain ⟨g,hg,hgb,_⟩:=hC.exists_homeomorph_image_sphere
  obtain ⟨hoff,hout,hin⟩:=jordan_disk_sides hJ h01 hg
  have hp : g 0 ∈ TauCeti.filledHull (J '' Icc 0 1) \ (J '' Icc 0 1):=hgb ▸ mem_image_of_mem g (mem_ball_self one_pos)
  obtain ⟨G,g1,g3,_,gS,g4,e,he⟩:=hC.exists_homeomorph_closedBall_filledHull hp
  have g2 : InjOn G (closedBall (0:ℂ) 1):=by
    intro u hu v hv h
    have h' : e ⟨u,hu⟩ = e ⟨v,hv⟩ := Subtype.ext (by rw [he,he];exact h)
    exact congrArg Subtype.val (e.injective h')
  have g6 : G '' sphere 0 1=J '' Icc 0 1:=gS.image_eq
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hsub : (sphere (0 : ℂ) 1) ⊆ closedBall 0 1 := sphere_subset_closedBall
  set v : ℝ → ℂ := fun t => invFunOn G (closedBall 0 1) (J t) with hv
  have hJm : MapsTo J (Icc 0 1) (G '' closedBall 0 1) := fun t ht => image_mono hsub (g6 ▸ mem_image_of_mem J ht)
  have hvc : ContinuousOn v (Icc 0 1) := (cont_inv (isCompact_closedBall _ _) g1 g2).comp hJ hJm
  have hGv : ∀ t ∈ Icc (0 : ℝ) 1, G (v t) = J t := fun t ht => invFunOn_eq (hJm ht)
  have hvn : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ = 1 := fun t ht => by
    obtain ⟨y, hy, he⟩ : J t ∈ G '' sphere 0 1 := g6 ▸ mem_image_of_mem J ht
    have : v t = y := by simp only [hv]; rw [← he]; exact g2.leftInvOn_invFunOn (hsub hy)
    rw [this]; simpa using hy
  have hvw := wind_circle hvc (by simp only [hv]; rw [h01]) (fun s hs t ht h => hi hs ht (by rw [← hGv s (Ico_subset_Icc_self hs), ← hGv t (Ico_subset_Icc_self ht)]; exact congrArg G h)) hvn
  -- `G u - G 0 = u k(u)`
  have hkc : ContinuousOn (dslope G 0) (closedBall 0 1) := fun u hu => by
    rcases eq_or_ne u 0 with rfl | h
    · exact (continuousAt_dslope_same.2 (g3.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))).continuousWithinAt
    · exact ((continuousWithinAt_dslope_of_ne h).2 (g1 u hu))
  have hk0 : ∀ u ∈ closedBall (0 : ℂ) 1, dslope G 0 u ≠ 0 := fun u hu h => by
    rcases eq_or_ne u 0 with rfl | hne
    · rw [dslope_same] at h
      exact GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball g3 (g2.mono ball_subset_closedBall) (mem_ball_self one_pos) h
    · rw [dslope_of_ne _ hne, slope_def_field, div_eq_zero_iff] at h
      rcases h with h | h
      · exact hne (g2 hu h00 (sub_eq_zero.1 h))
      · exact hne (by simpa using h)
  have hku : ∀ u, G u - G 0 = u * dslope G 0 u := fun u => by have := sub_smul_dslope G 0 u; rw [sub_zero, smul_eq_mul] at this; exact this.symm
  obtain ⟨M,m1,m2⟩:=exists_log_disk hkc (w:=0) (fun u hu=>hk0 u (mem_closedBall_zero_iff.mpr hu))
  simp only [sub_zero] at m2
  obtain ⟨L, l1, l2⟩ := exists_log_path hvc (q := 0) fun t ht h0 => by have := hvn t ht; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hvm : MapsTo v (Icc 0 1) (closedBall 0 1) := fun t ht => by rw [mem_closedBall_zero_iff, hvn t ht]
  have e1 := wind_eq l1 l2
  have e2 := wind_eq (J := J) (q := g 0) (L := fun t => L t + M (v t)) (l1.add (m1.comp hvc hvm)) fun t ht => by
    rw [exp_add, l2 t ht, m2 (v t) (mem_closedBall_zero_iff.mp (hvm ht)), sub_zero, ← hku, hGv t ht, g4]
  have hv01 : v 1 = v 0 := by simp only [hv]; rw [h01]
  beta_reduce at e2
  rw [hv01] at e2
  have hw : wind J (g 0) = wind v 0 := mul_left_cancel₀ two_pi_I_ne_zero (by rw [← e1, ← e2]; ring)
  refine ⟨wind J (g 0),by rw[hw];exact hvw,?_⟩
  intro q hq
  have hBall:q∈g '' ball (0:ℂ) 1:=hgb.symm ▸ hq
  obtain ⟨u,hu,rfl⟩:=hBall
  exact hin u 0 (mem_ball_zero_iff.1 hu) (by simp)

end GeneralMultibrot.UnboundedJordanIndex
