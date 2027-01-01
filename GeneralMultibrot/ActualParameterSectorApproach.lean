/- True local preconnected approach in a physical parameter ray
sector, via actual truncated Jordan domains and one-point cuts.
This is the parameter-plane counterpart of ActualSectorJordanApproach. -/
module
public import GeneralMultibrot.ActualParameterRaySectors
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Approach
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval

noncomputable section
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.PrimitiveExteriorSeparation GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding continuous_extendLanding)
open GeneralMultibrot.ActualDynamicalRaySectors (one_point_cut_component_meets_outside)
open TauCeti Classical

namespace GeneralMultibrot.ActualParameterSectorApproach
set_option maxHeartbeats 1500000

theorem scaledPotential_zero_of_mem {d : ℕ} (hd : 2≤d) {z : ℂ} (hz : z∈multibrotSet d) :
    scaledPotential d z=0 := by simp [scaledPotential,(greenPotential_zero_iff_mem hd).2 hz]

theorem scaledPotential_pos_of_not_mem {d : ℕ} (hd : 2≤d) {z : ℂ} (hz : z∉multibrotSet d) :
    0<scaledPotential d z := mul_pos (by exact_mod_cast (show 0<d by omega)) (greenPotential_pos_of_not_mem hd hz)

theorem actual_parameter_truncated_sector_preconnected {d : ℕ} (hd : 2≤d) (E : ExteriorData d) {A B cap : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hcap : 0<cap)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q)) :
    IsPreconnected (connectedComponentIn (actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q)ᶜ
      (parameterStrip E (1,(A+B)/2)) ∩ {z : ℂ | scaledPotential d z<cap}) := by
  let G := actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q
  let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  let W := connectedComponentIn Gᶜ (parameterStrip E (1,(B+A+1)/2))
  let T := U ∩ {z : ℂ | scaledPotential d z<cap}
  let ES := parameterExteriorSector E A B
  let H := parameterExteriorSector E B (A+1)
  obtain ⟨hUo,hWo,hDis,_,hEU,hHW⟩ :=
    parameter_ray_pair_two_components hd E hAB hB1 hlandA hlandB
  have hLine := actual_parameter_closed_pair_line hd E hlandA hlandB
  have hgc : Continuous (fun z : ℂ=>scaledPotential d z) :=
    continuous_scaledPotential hd
  let G' := G ∪ {z : ℂ | cap≤scaledPotential d z}
  have hG' : IsClosed G' := hLine.1.union (isClosed_le continuous_const hgc)
  have hLine' : CutTopology.Line (multibrotSet d) G' q := by
    refine ⟨hG',?_⟩
    have he : multibrotSet d ∩ {z : ℂ | cap≤scaledPotential d z}=∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz,hzg⟩
      have h0 := scaledPotential_zero_of_mem hd hz
      exact (not_le_of_gt hcap) (h0 ▸ hzg)
    change multibrotSet d ∩ (G ∪ {z : ℂ | cap≤scaledPotential d z})={q}
    rw [inter_union_distrib_left,he,union_empty,hLine.2]
  let J : Set ℂ := parameterStrip E '' (Ioo 0 cap ×ˢ Ioo A B)
  have hJcon : IsPreconnected J := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_parameterStrip E).mono (fun _ h=>h.1.1))
  have hJsub : J⊆T := by
    rintro _ ⟨⟨s,θ⟩,⟨hs,hθ⟩,rfl⟩
    exact ⟨hEU ⟨(s,θ),⟨hs.1,hθ⟩,rfl⟩,by
      change scaledPotential d (parameterStrip E (s,θ))<cap
      rw [parameterStrip_potential E hs.1]; exact hs.2⟩
  have hTsub : T⊆G'ᶜ := by
    intro z hz hbad
    rcases hbad with h|h
    · exact connectedComponentIn_subset _ _ hz.1 h
    · have hh : scaledPotential d z<cap := hz.2
      exact (not_le_of_gt hh) h
  let b := parameterStrip E (cap/2,(A+B)/2)
  have hbJ : b∈J :=
    ⟨(cap/2,(A+B)/2),⟨⟨half_pos hcap,half_lt_self hcap⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
  refine isPreconnected_of_forall b ?_
  intro x hx
  let C := connectedComponentIn G'ᶜ x
  have hxC : x∈C := mem_connectedComponentIn (hTsub hx)
  have hCcon : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCsub : C⊆G'ᶜ := connectedComponentIn_subset _ _
  have hCG : C⊆Gᶜ := fun z hz hzG => hCsub hz (Or.inl hzG)
  have hCU : C⊆U := by
    have h := hCcon.subset_connectedComponentIn hxC hCG
    rwa [← connectedComponentIn_eq hx.1] at h
  have hCT : C⊆T := by
    intro z hz
    refine ⟨hCU hz,?_⟩
    change scaledPotential d z<cap
    exact lt_of_not_ge (fun hh => hCsub hz (Or.inr hh))
  obtain ⟨z,hzC,hzK⟩ := one_point_cut_component_meets_outside (isCompact_multibrotSet_of_two_le hd)
    hLine' (hTsub hx)
  have hzG := scaledPotential_pos_of_not_mem hd hzK
  have hzE : z∈ES := (parameter_exterior_point_on_one_side hd E hAB hB1 hlandA hlandB hzG (hCG hzC)).resolve_right
    (fun hzH => Set.disjoint_left.mp hDis (hCU hzC) (hHW hzH))
  have hzJ : z∈J := by
    obtain ⟨⟨s,θ⟩,⟨hs,hθ⟩,rfl⟩ := hzE
    have hsc : s<cap := by
      have hh := (hCT hzC).2
      change scaledPotential d (parameterStrip E (s,θ))<cap at hh
      rwa [parameterStrip_potential E hs] at hh
    exact ⟨(s,θ),⟨⟨hs,hsc⟩,hθ⟩,rfl⟩
  have hJC := hJcon.subset_connectedComponentIn hzJ (hJsub.trans hTsub)
  rw [← connectedComponentIn_eq hzC] at hJC
  exact ⟨C,hCT,hJC hbJ,hxC,hCcon⟩

noncomputable def capLoop {d : ℕ} (E : ExteriorData d) (A B H : ℝ) (q : ℂ) (t : ℝ) : ℂ :=
  if t≤1 then completedParameterRay E A q (H*t)
  else if t≤2 then parameterStrip E (H,A+(t-1)*(B-A))
  else completedParameterRay E B q (H*(3-t))

theorem capLoop_continuous {d : ℕ} (E : ExteriorData d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q)) :
    Continuous (capLoop E A B H q) := by
  let f := fun t : ℝ=>completedParameterRay E A q (H*t)
  let g := fun t : ℝ=>parameterStrip E (H,A+(t-1)*(B-A))
  let h := fun t : ℝ=>completedParameterRay E B q (H*(3-t))
  have hf : Continuous f := (completedParameterRay_continuous E hlandA).comp (by fun_prop)
  have hh : Continuous h := (completedParameterRay_continuous E hlandB).comp (by fun_prop)
  have hg : Continuous g := (continuousOn_parameterStrip E).comp_continuous (by fun_prop)
    (fun _ => hH)
  have hgh : Continuous ((Iic (2:ℝ)).piecewise g h) := by
    refine hg.piecewise ?_ hh
    intro t ht
    have he : t=2 := by simpa using ht
    subst t
    dsimp [g,h,completedParameterRay,extendLanding]
    have h1 : H*(3-2)=H := by ring
    have h2 : A+(2-1)*(B-A)=B := by ring
    rw [h1,h2,ite_eq_left hH]
  have hfg : Continuous ((Iic (1:ℝ)).piecewise f ((Iic (2:ℝ)).piecewise g h)) := by
    refine hf.piecewise ?_ hgh
    intro t ht
    have he : t=1 := by simpa using ht
    subst t
    simp only [Set.piecewise,ite_eq_left (show (1:ℝ)∈Iic 2 by norm_num)]
    dsimp [f,g,completedParameterRay,extendLanding]
    simp [hH]
  exact hfg

theorem capLoop_injective_Ico {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H) (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q)) :
    InjOn (capLoop E A B H q) (Ico 0 3) := by
  have hAg := completedParameterRay_potential hd E hlandA
  have hBg := completedParameterRay_potential hd E hlandB
  suffices key : ∀ x∈Ico (0:ℝ) 3,∀ y∈Ico (0:ℝ) 3,x≤y →
      capLoop E A B H q x=capLoop E A B H q y → x=y by
    intro x hx y hy he
    rcases le_total x y with h|h
    · exact key x hx y hy h he
    · exact (key y hy x hx h he.symm).symm
  intro x hx y hy hxy he
  by_cases hx1 : x≤1
  · by_cases hy1 : y≤1
    · rw [capLoop,capLoop,ite_eq_left hx1,ite_eq_left hy1] at he
      have eg := congrArg (scaledPotential d) he
      rw [hAg _ (mul_nonneg hH.le hx.1),hAg _ (mul_nonneg hH.le hy.1)] at eg
      exact mul_left_cancel₀ hH.ne' eg
    · by_cases hy2 : y≤2
      · rw [capLoop,capLoop,ite_eq_left hx1,ite_eq_right hy1,ite_eq_left hy2] at he
        have eg := congrArg (scaledPotential d) he
        rw [hAg _ (mul_nonneg hH.le hx.1),parameterStrip_potential E hH] at eg
        have hx' : x=1 := by
          have ee : H*x=H*1 := by simpa using eg
          exact mul_left_cancel₀ hH.ne' ee
        subst x
        rw [completedParameterRay,extendLanding,mul_one,ite_eq_left hH] at he
        obtain ⟨_,j,hj⟩ := (parameterStrip_fibers E (q:=(H,A)) hH (q':=(H,A+(y-1)*(B-A))) hH).mp he
        have hyA : A<A+(y-1)*(B-A) := by linarith [mul_pos (sub_pos.mpr (lt_of_not_ge hy1)) (sub_pos.mpr hAB)]
        have hyB : A+(y-1)*(B-A)≤B := by nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr hAB.le)]
        exact (no_integer_turn hyA (hyB.trans_lt hB1) j hj).elim
      · rw [capLoop,capLoop,ite_eq_left hx1,ite_eq_right hy1,ite_eq_right hy2] at he
        have hyt : 0<H*(3-y) := mul_pos hH (sub_pos.mpr hy.2)
        have eg := congrArg (scaledPotential d) he
        rw [hAg _ (mul_nonneg hH.le hx.1),hBg _ hyt.le] at eg
        have hxt : 0<H*x := eg.symm ▸ hyt
        rw [completedParameterRay,extendLanding,ite_eq_left hxt,completedParameterRay,extendLanding,ite_eq_left hyt] at he
        obtain ⟨_,j,hj⟩ := (parameterStrip_fibers E hxt hyt).mp he
        exact (no_integer_turn hAB hB1 j hj).elim
  · have hy1 : ¬ y≤1 := fun h => hx1 (hxy.trans h)
    by_cases hx2 : x≤2
    · by_cases hy2 : y≤2
      · rw [capLoop,capLoop,ite_eq_right hx1,ite_eq_right hy1,ite_eq_left hx2,ite_eq_left hy2] at he
        obtain ⟨_,j,hj⟩ := (parameterStrip_fibers E hH hH).mp he
        change A+(y-1)*(B-A)=A+(x-1)*(B-A)+(j:ℝ) at hj
        have hxA : A<A+(x-1)*(B-A) := by linarith [mul_pos (sub_pos.mpr (lt_of_not_ge hx1)) (sub_pos.mpr hAB)]
        have hyB : A+(y-1)*(B-A)≤B := by nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr hAB.le)]
        by_cases hxy' : x=y
        · exact hxy'
        · have hlt : x<y := lt_of_le_of_ne hxy hxy'
          have hθ : A+(x-1)*(B-A)<A+(y-1)*(B-A) := by nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hAB)]
          exact (no_integer_turn hθ (by linarith) j hj).elim
      · rw [capLoop,capLoop,ite_eq_right hx1,ite_eq_right hy1,ite_eq_left hx2,ite_eq_right hy2] at he
        have eg := congrArg (scaledPotential d) he
        rw [parameterStrip_potential E hH,hBg _ (mul_nonneg hH.le (sub_nonneg.mpr hy.2.le))] at eg
        have heq : H*1=H*(3-y) := by simpa using eg
        have hyEq := mul_left_cancel₀ hH.ne' heq
        exact (hy2 (by linarith)).elim
    · have hy2 : ¬ y≤2 := fun h=>hx2 (hxy.trans h)
      rw [capLoop,capLoop,ite_eq_right hx1,ite_eq_right hy1,ite_eq_right hx2,ite_eq_right hy2] at he
      have eg := congrArg (scaledPotential d) he
      rw [hBg _ (mul_nonneg hH.le (sub_nonneg.mpr hx.2.le)),
        hBg _ (mul_nonneg hH.le (sub_nonneg.mpr hy.2.le))] at eg
      have heq := mul_left_cancel₀ hH.ne' eg
      linarith

noncomputable def capJordan {d : ℕ} (E : ExteriorData d) (A B H : ℝ) (q : ℂ) : Set ℂ :=
  capLoop E A B H q '' Icc 0 3

theorem capJordan_curve {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H) (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q)) :
    IsJordanCurve (capJordan E A B H q) := by
  refine isJordanCurve_image_Icc (by norm_num : (0:ℝ)<3)
    (capLoop_continuous E hH hlandA hlandB).continuousOn ?_
    (capLoop_injective_Ico hd E hH hAB hB1 hlandA hlandB)
  norm_num [capLoop,completedParameterRay,extendLanding]

/-- The closed Jordan loop is exactly the two truncated rays and the
    actual cap arc. -/
theorem capJordan_eq_three_arcs {d : ℕ} (E : ExteriorData d) {A B H : ℝ} {q : ℂ}
    (hH : 0<H) (hAB : A<B) :
    capJordan E A B H q =
      (completedParameterRay E A q '' Icc 0 H ∪
       parameterStrip E '' ({H} ×ˢ Icc A B)) ∪ completedParameterRay E B q '' Icc 0 H := by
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
        rw [capLoop,ite_eq_left ht,ht',mul_one,completedParameterRay,extendLanding,ite_eq_left hH,hθ']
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
        rw [capLoop,ite_eq_right ht1,ite_eq_left ht,ht',hu',completedParameterRay,extendLanding,ite_eq_left hH,
          show A+(2-1)*(B-A)=B by ring]
      · rw [capLoop,ite_eq_right ht1,ite_eq_right ht,
          show H*(3-t)=u by dsimp [t]; field_simp; ring]

/-- The true sector below a positive potential is exactly a bounded Jordan
    domain, because its frontier is contained in the actual Jordan loop
    and it misses that loop. -/
theorem actual_truncated_sector_jordan_domain {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H) (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q)) :
    IsJordanDomain (connectedComponentIn (actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q)ᶜ
      (parameterStrip E (1,(A+B)/2)) ∩ {z : ℂ | scaledPotential d z<H}) := by
  let G := actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q
  let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  let W := connectedComponentIn Gᶜ (parameterStrip E (1,(B+A+1)/2))
  let S := U∩{z : ℂ | scaledPotential d z<H}
  let J := capJordan E A B H q
  have hJ := capJordan_curve hd E hH hAB hB1 hlandA hlandB
  have hJformula := capJordan_eq_three_arcs E (q:=q) hH hAB
  have hLine := actual_parameter_closed_pair_line hd E hlandA hlandB
  have hgc : Continuous (fun z : ℂ=>scaledPotential d z) :=
    continuous_scaledPotential hd
  obtain ⟨hUo,hWo,hDis,_,hEU,hHW⟩ :=
    parameter_ray_pair_two_components hd E hAB hB1 hlandA hlandB
  have hSo : IsOpen S := hUo.inter (isOpen_lt hgc continuous_const)
  have hSp : IsPreconnected S := actual_parameter_truncated_sector_preconnected hd E hAB hB1 hH hlandA hlandB
  have hSb : Bornology.IsBounded S :=
    (isBounded_parameterPotential_sublevel hd (H/(d:ℝ))).subset (fun z hz=>by
      change greenPotential d z 0≤H/(d:ℝ)
      rw [le_div_iff₀ (by exact_mod_cast (show 0<d by omega)),mul_comm]
      exact hz.2.le)
  have hAg := completedParameterRay_potential hd E hlandA
  have hBg := completedParameterRay_potential hd E hlandB
  have hSJ : S⊆Jᶜ := by
    intro z hz hzJ
    change z∈capJordan E A B H q at hzJ
    rw [hJformula] at hzJ
    rcases hzJ with (hA|⟨⟨v,θ⟩,⟨hv,hθ⟩,rfl⟩)|hB
    · exact connectedComponentIn_subset _ _ hz.1 (Or.inl (image_mono Icc_subset_Ici_self hA))
    · change v=H at hv; subst v
      have h1 := hz.2
      change scaledPotential d (parameterStrip E (H,θ))<H at h1
      rw [parameterStrip_potential E hH] at h1
      exact (lt_irrefl H) h1
    · exact connectedComponentIn_subset _ _ hz.1 (Or.inr (image_mono Icc_subset_Ici_self hB))
  have hFJ : frontier S⊆J := by
    intro z hz
    have hzUcl : z∈closure U := closure_mono inter_subset_left hz.1
    have hSsub : S⊆{z : ℂ | scaledPotential d z≤H} := by
      intro z hz
      exact show scaledPotential d z≤H from hz.2.le
    have hzH : scaledPotential d z≤H := closure_minimal hSsub
      (isClosed_le hgc continuous_const) hz.1
    by_cases hzU : z∈U
    · have he : scaledPotential d z=H := eq_of_le_of_not_lt hzH (fun h => hz.2 (hSo.interior_eq.symm ▸ ⟨hzU,h⟩))
      have hgpos : 0<scaledPotential d z := he.symm ▸ hH
      have hzG : z∉G := connectedComponentIn_subset _ _ hzU
      rcases parameter_exterior_point_on_one_side hd E hAB hB1 hlandA hlandB hgpos hzG with hE|hE
      · obtain ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩ := hE
        rw [parameterStrip_potential E ht] at he
        change t=H at he
        subst t
        change parameterStrip E (H,θ)∈capJordan E A B H q
        rw [hJformula]
        exact Or.inl (Or.inr ⟨(H,θ),⟨rfl,⟨hθ.1.le,hθ.2.le⟩⟩,rfl⟩)
      · exact (Set.disjoint_left.mp hDis hzU (hHW hE)).elim
    · have hzG := (CutTopology.closure_comp hLine.1 _ hzUcl).resolve_left hzU
      change z∈capJordan E A B H q
      rw [hJformula]
      rcases hzG with h|h
      · obtain ⟨u,hu,rfl⟩ := h
        rw [hAg u hu] at hzH
        exact Or.inl (Or.inl ⟨u,⟨hu,hzH⟩,rfl⟩)
      · obtain ⟨u,hu,rfl⟩ := h
        rw [hBg u hu] at hzH
        exact Or.inr ⟨u,⟨hu,hzH⟩,rfl⟩
  let p := parameterStrip E (H/2,(A+B)/2)
  have hpS : p∈S := by
    refine ⟨hEU ⟨(H/2,(A+B)/2),⟨half_pos hH,⟨by linarith,by linarith⟩⟩,rfl⟩,?_⟩
    change scaledPotential d (parameterStrip E (H/2,(A+B)/2))<H
    rw [parameterStrip_potential E (half_pos hH)]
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
theorem actual_sector_local_approach {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q))
    {r : ℝ} (hr : 0<r) :
    let U := connectedComponentIn (actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q)ᶜ
      (parameterStrip E (1,(A+B)/2))
    ∃ δ>0,∃ P⊆U∩ball q r,IsPreconnected P ∧ U∩ball q δ⊆P := by
  dsimp only
  let U := connectedComponentIn (actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q)ᶜ
    (parameterStrip E (1,(A+B)/2))
  let S := U∩{z : ℂ | scaledPotential d z<1}
  have hJ : IsJordanDomain S := actual_truncated_sector_jordan_domain hd E one_pos hAB hB1 hlandA hlandB
  obtain ⟨η,hη,P,hP,hPc,hPcover⟩ := hJ.exists_isPreconnected_inter_ball_subset (a:=q) hr
  have h0 : scaledPotential d q=0 := by
    simpa [completedParameterRay,extendLanding] using completedParameterRay_potential hd E hlandA 0 le_rfl
  have hgc : Continuous (fun z : ℂ=>scaledPotential d z) :=
    continuous_scaledPotential hd
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (hgc.continuousAt (Iio_mem_nhds (show scaledPotential d q<1 by rw [h0]; norm_num)))
  refine ⟨min δ η,lt_min hδ hη,P,?_,hPc,?_⟩
  · exact hP.trans (fun z hz=>⟨hz.1.1,hz.2⟩)
  · intro z hz
    exact hPcover ⟨⟨hz.1,hδsub (ball_subset_ball (min_le_left _ _) hz.2)⟩,
      ball_subset_ball (min_le_right _ _) hz.2⟩


/-- The genuine sector has connected local neighborhood traces at its landing point. -/
theorem actual_sector_isPreconnectedApproachAt {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q)) :
    TauCeti.IsPreconnectedApproachAt
      (connectedComponentIn (actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q)ᶜ
        (parameterStrip E (1,(A+B)/2))) q := by
  rw [TauCeti.isPreconnectedApproachAt_def]
  intro s hs
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨δ,hδ,P,hP,hPc,htrace⟩ := actual_sector_local_approach hd E hAB hB1 hlandA hlandB hr
  let U := connectedComponentIn (actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q)ᶜ
    (parameterStrip E (1,(A+B)/2))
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

end GeneralMultibrot.ActualParameterSectorApproach
