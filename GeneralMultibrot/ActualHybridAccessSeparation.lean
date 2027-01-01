/-
Private general-degree Multibrot.
A genuine local hybrid conjugacy cannot identify two actual external
accesses which separate nonempty pieces of its marked little filled set.
Only a full low collar and actual periodic (or preperiodic) landed model
rays are used, without general local connectivity.
-/
module
public import GeneralMultibrot.ActualHybridPhaseEquivariance
public import GeneralMultibrot.ActualCutPointTwoRays
public import GeneralMultibrot.CanonicalCircularSideLabel
public import GeneralMultibrot.ExternalRaySegmentShrink
public import GeneralMultibrot.ActualCharacteristicParameterWake

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ExternalRaySegmentShrink GeneralMultibrot.ActualCutPointTwoRays
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualHybridAccessSeparation
set_option maxHeartbeats 2400000

/-- A true Böttcher inverse maps every sufficiently low round collar to
a prescribed open neighborhood of the whole actual filled set. -/
theorem low_round_inside {d:ℕ} (hd:2≤d) {a:ℂ} (ha:a∈multibrotSet d)
    {O:Set ℂ} (hO:IsOpen O) (hK:filledJuliaSet d a⊆O) :
    ∃ r>1,∀ w:ℂ,1<‖w‖→‖w‖<r→ globalChi d hd a w∈O := by
  obtain ⟨h,hh,hLow⟩ := low_green_inside hd a hO hK
  refine ⟨Real.exp h,Real.one_lt_exp_iff.mpr hh,?_⟩
  intro w hw hw'
  have hDom:(a,w)∈dynamicalRound d := by
    change Real.exp (greenPotential d a 0)<‖w‖
    rw [greenPotential_zero_of_mem hd ha,Real.exp_zero]
    exact hw
  apply hLow
  change greenPotential d a (globalChi d hd a w)≤h
  have e := (globalChart d hd).phi_norm _ ((globalChart d hd).chi_maps _ hDom)
  change ‖globalPhi d hd a (globalChi d hd a w)‖ =
    Real.exp (greenPotential d a (globalChi d hd a w)) at e
  rw [show globalPhi d hd a (globalChi d hd a w)=w from
    (globalChart d hd).phi_chi _ hDom] at e
  exact (Real.exp_lt_exp.mp (e ▸ hw')).le

theorem chi_continuous_on_exterior {d:ℕ} (hd:2≤d) {a:ℂ} (ha:a∈multibrotSet d) :
    ContinuousOn (globalChi d hd a) {w:ℂ | 1<‖w‖} :=
  (globalChart d hd).chi_cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun w hw=>by
      change Real.exp (greenPotential d a 0)<‖w‖
      rwa [greenPotential_zero_of_mem hd ha,Real.exp_zero])

/-- If a genuine separating line cuts compact K only at b,
each nonempty open-side piece has a landed model ray after a marked
continuous injective chart, with a different ideal phase from a known
ray landing at J b. -/
theorem model_ray_on_marked_side {d:ℕ} (hd:2≤d) {a:ℂ}
    (ha:a∈multibrotSet d) {K V G S:Set ℂ} {b:ℂ}
    (hK:IsCompact K) (hb:b∈K) (hKV:K⊆V)
    (hCut:K∩G={b}) (hS:IsOpen S) (hSG:S⊆Gᶜ) (hCl:closure S⊆S∪G)
    (hSide:(K∩S).Nonempty)
    {J:ℂ→ℂ} (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hJopen:∀ W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hVo:IsOpen V) (hImg:J '' K=filledJuliaSet d a) {p:ℂ}
    (hp:‖p‖=1)
    (hpLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a p) (𝓝[>] 0) (𝓝 (J b))) :
    ∃ u:ℂ,‖u‖=1 ∧ u≠p ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        rayPt (fun p=>globalChi d hd p.1 p.2) a u t∈J '' (V∩S) := by
  let D:=J '' (K∩S)
  have hbG:b∈G := by
    have h:b∈({b}:Set ℂ) := rfl
    rw [←hCut] at h
    exact h.2
  have hDS:D⊆filledJuliaSet d a := by
    rw [←hImg]
    exact image_mono inter_subset_left
  have hbD:J b∉D := by
    rintro ⟨x,hx,he⟩
    have hx' := hJi (hKV hx.1) (hKV hb) he
    exact hSG hx.2 (hx'.symm ▸ hbG)
  have he:(K∩S)∪{b}=(K∩closure S)∪{b} := by
    ext x;constructor
    · rintro (hx|hx)
      · exact Or.inl ⟨hx.1,subset_closure hx.2⟩
      · exact Or.inr hx
    · rintro (hx|hx)
      · rcases hCl hx.2 with h|h
        · exact Or.inl ⟨hx.1,h⟩
        · exact Or.inr (by rw [←hCut];exact ⟨hx.1,h⟩)
      · exact Or.inr hx
  have hDClosed:IsClosed (D∪{J b}) := by
    change IsClosed ((J '' (K∩S))∪{J b})
    rw [← image_singleton,←image_union,he]
    exact (((hK.inter_right isClosed_closure).union isCompact_singleton).image_of_continuousOn
      (hJc.mono (union_subset (inter_subset_left.trans hKV) (singleton_subset_iff.mpr (hKV hb))))).isClosed
  have hDiff:filledJuliaSet d a\D=J '' (K\S) := by
    rw [←hImg]
    ext y; constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,fun h=>hy ⟨x,⟨hx,h⟩,rfl⟩⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,hx.1,rfl⟩,?_⟩
      rintro ⟨z,hz,hz'⟩
      exact hx.2 ((hJi (hKV hz.1) (hKV hx.1) hz') ▸ hz.2)
  have hDC:IsClosed (filledJuliaSet d a\D) := by
    rw [hDiff]
    exact ((hK.diff hS).image_of_continuousOn (hJc.mono (sdiff_subset.trans hKV))).isClosed
  obtain ⟨y,hy,θ,hθ⟩ := any_piece_contains_landed_ray hd ha hDS hbD hDClosed hDC (hSide.image J)
  have hy' : y∈J '' (V∩S) := image_mono (inter_subset_inter_left S hKV) hy
  have hne : y≠J b := fun e=>hbD (e ▸ hy)
  have hθLand : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ)) (𝓝[>] 0) (𝓝 y) := hθ
  refine ⟨phaseAngle θ,norm_phaseAngle θ,?_,hθLand.eventually
    ((hJopen _ (hVo.inter hS) inter_subset_left).mem_nhds hy')⟩
  intro h
  exact hne (tendsto_nhds_unique (h ▸ hθLand) hpLand)

/-- Actual phase separation, including the case where the ambient
Julia set itself is not locally connected. The nonempty geometric
pieces of the little filled set on both sides are genuine hypotheses;
they cannot be replaced by a count of arbitrary co-landing rays. -/
theorem transferred_phases_distinct_of_two_sides {d:ℕ} (hd:2≤d)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b))
    {K V:Set ℂ} (hK:IsCompact K) (hb:b∈K) (hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V) (hKV:K⊆V)
    {J:ℂ→ℂ} (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hJopen:∀ W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    {p q:ℂ} (hp:‖p‖=1) (hq:‖q‖=1)
    (hpLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a p) (𝓝[>] 0) (𝓝 (J b)))
    (hpLim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 p))
    (hqLim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 q))
    (hSides :
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
      (K∩U).Nonempty ∧ (K∩W).Nonempty) :
    p≠q := by
  intro heq
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  have hG : CutTopology.Line (filledJuliaSet d c) G b := actual_closed_pair_line hd hc hA hB
  have hCut : K∩G={b} := by
    ext z;constructor
    · rintro ⟨hzK,hzG⟩
      rw [←hG.2]
      exact ⟨hKG hzK,hzG⟩
    · intro hz
      have he:z=b := hz
      have hz' : z∈filledJuliaSet d c ∩ G := by rw [hG.2]; exact hz
      have hzG : z∈G := hz'.2
      exact ⟨he.symm ▸ hb,hzG⟩
  obtain ⟨hU,hW,hdis,hcover,_,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  have hUS : U⊆Gᶜ := connectedComponentIn_subset _ _
  have hWS : W⊆Gᶜ := connectedComponentIn_subset _ _
  have witness (S:Set ℂ) (hS:IsOpen S) (hSG:S⊆Gᶜ) (hCl:closure S⊆S∪G)
      (hSide:(K∩S).Nonempty) :
      ∃ u:ℂ,‖u‖=1 ∧ u≠p ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
        rayPt (fun p=>globalChi d hd p.1 p.2) a u t∈J '' (V∩S) := by
    exact model_ray_on_marked_side hd ha hK hb hKV hCut hS hSG hCl hSide
      hJc hJi hJopen hVo hImg hp hpLand
  obtain ⟨u,hu,hup,hut⟩ := witness U hU hUS (CutTopology.closure_comp hG.1 _) hSides.1
  obtain ⟨v,hv,hvp,hvt⟩ := witness W hW hWS (CutTopology.closure_comp hG.1 _) hSides.2
  have hJV : IsOpen (J '' V) := hJopen V hVo (subset_refl _)
  have hJVK : filledJuliaSet d a⊆J '' V := by
    rw [←hImg]
    exact image_mono hKV
  obtain ⟨r,hr,hLow⟩ := low_round_inside hd ha hJV hJVK
  let O:Set ℂ:={w|1<‖w‖∧‖w‖<r}
  let U':Set ℂ:=O∩(globalChi d hd a)⁻¹' (J '' (V∩U))
  let W':Set ℂ:=O∩(globalChi d hd a)⁻¹' (J '' (V∩W))
  let C':Set ℂ:=O∩(globalChi d hd a)⁻¹' (J '' (V∩G))
  have hO:IsOpen O:=(isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hχ : ContinuousOn (globalChi d hd a) O := (chi_continuous_on_exterior hd ha).mono
    (fun z hz=>hz.1)
  have hU':IsOpen U' := hχ.isOpen_inter_preimage hO (hJopen _ (hVo.inter hU) inter_subset_left)
  have hW':IsOpen W' := hχ.isOpen_inter_preimage hO (hJopen _ (hVo.inter hW) inter_subset_left)
  have hDis':Disjoint U' W' := disjoint_left.2 (by
    rintro z ⟨hz,x,hx,he⟩ ⟨_,y,hy,he'⟩
    have e := hJi hx.1 hy.1 (he.trans he'.symm)
    exact disjoint_left.1 hdis hx.2 (e.symm ▸ hy.2))
  have hCover':U'∪W'=O\C' := by
    ext z;constructor
    · rintro (⟨hz,x,hx,he⟩|⟨hz,x,hx,he⟩)
      · refine ⟨hz,?_⟩
        rintro ⟨_,y,hy,he'⟩
        exact hUS hx.2 ((hJi hx.1 hy.1 (he.trans he'.symm)).symm ▸ hy.2)
      · refine ⟨hz,?_⟩
        rintro ⟨_,y,hy,he'⟩
        exact hWS hx.2 ((hJi hx.1 hy.1 (he.trans he'.symm)).symm ▸ hy.2)
    · rintro ⟨hz,hn⟩
      obtain ⟨x,hx,he⟩ := hLow z hz.1 hz.2
      have hxG : x∉G := fun h=>hn ⟨hz,x,⟨hx,h⟩,he⟩
      have hxC:x∈Gᶜ := hxG
      have hxUW:x∈U∪W := by change U∪W=Gᶜ at hcover; rwa [hcover]
      rcases hxUW with hh|hh
      · exact Or.inl ⟨hz,x,⟨hx,hh⟩,he⟩
      · exact Or.inr ⟨hz,x,⟨hx,hh⟩,he⟩
  have inClosure (S:Set ℂ) {w:ℂ} (hw:‖w‖=1)
      (hTail:∀ᶠ t in 𝓝[>] (0:ℝ),
        rayPt (fun p=>globalChi d hd p.1 p.2) a w t∈J '' (V∩S)) :
      w∈closure (O∩(globalChi d hd a)⁻¹' (J '' (V∩S))) := by
    have hlim:Tendsto (fun t:ℝ=>(Real.exp t:ℂ)*w) (𝓝[>] 0) (𝓝 w) := by
      have e : Tendsto (fun t:ℝ=>(Real.exp t:ℂ)*w) (𝓝 (0:ℝ))
          (𝓝 ((Real.exp 0:ℂ)*w)) := (by fun_prop : Continuous (fun t:ℝ=>(Real.exp t:ℂ)*w)).tendsto 0
      simpa using e.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hlim
    filter_upwards [hTail,self_mem_nhdsWithin,hlim.norm.eventually (gt_mem_nhds (hw ▸ hr))]
      with t ht ht0 ht'
    refine ⟨⟨?_,ht'⟩,ht⟩
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos t).le,hw,mul_one,Real.one_lt_exp_iff]
    exact ht0
  have huC:u∈closure U' := inClosure U hu hut
  have hvC:v∈closure W' := inClosure W hv hvt
  have hCuts:∀ z∈closure C',‖z‖=1→z=p := by
    intro z hz hzN
    by_contra hzp
    let ε := dist z p/3
    have hε:0<ε := div_pos (dist_pos.mpr hzp) (by norm_num)
    obtain ⟨h₁,h₁p,hlim₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpLim ε hε
    obtain ⟨h₂,h₂p,hlim₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hqLim ε hε
    let h := min h₁ h₂
    have hh:0<h := lt_min h₁p h₂p
    let Vsmall:=V∩{x:ℂ|greenPotential d c x<h}
    have hGcont:Continuous (greenPotential d c):=(continuous_greenPotential d hd).comp
      (continuous_const.prodMk continuous_id)
    have hVsmall:IsOpen Vsmall:=hVo.inter (isOpen_lt hGcont continuous_const)
    have hSub:K⊆Vsmall:=fun x hx=>⟨hKV hx,by change greenPotential d c x<h;rw [greenPotential_zero_of_mem_filled hd (hKG hx)];exact hh⟩
    have hModel:filledJuliaSet d a⊆J '' Vsmall:=by
      rw [←hImg];exact image_mono hSub
    obtain ⟨r',hr',hSmall⟩ := low_round_inside hd ha
      (hJopen Vsmall hVsmall inter_subset_left) hModel
    have hnear:IsOpen ({w:ℂ|‖w‖<r'}∩ball z ε) :=
      (isOpen_lt continuous_norm continuous_const).inter isOpen_ball
    have hzNear:z∈({w:ℂ|‖w‖<r'}∩ball z ε) :=
      ⟨by change ‖z‖<r';rw [hzN];exact hr',mem_ball_self hε⟩
    obtain ⟨w,hw,hwC⟩ := mem_closure_iff_nhds.mp hz _ (hnear.mem_nhds hzNear)
    obtain ⟨x,hx,hex⟩ := hwC.2
    obtain ⟨x',hx',hex'⟩ := hSmall w hwC.1.1 hw.1
    have he := hJi hx.1 hx'.1 (hex.trans hex'.symm)
    have hxLow:greenPotential d c x<h := he.symm ▸ hx'.2
    have hwDom:(a,w)∈dynamicalRound d := by
      change Real.exp (greenPotential d a 0)<‖w‖
      rw [greenPotential_zero_of_mem hd ha,Real.exp_zero]
      exact hwC.1.1
    have hφx:globalPhi d hd a (J x)=w := by
      rw [hex]
      exact (globalChart d hd).phi_chi _ hwDom
    have hxNe:x≠b := by
      intro ex
      have hKx:J x∈filledJuliaSet d a := by
        rw [←hImg];exact ⟨x,ex.symm ▸ hb,rfl⟩
      have hwPos := (globalChart d hd).chi_maps _ hwDom
      change greenPotential d a 0<greenPotential d a (globalChi d hd a w) at hwPos
      rw [←hex,greenPotential_zero_of_mem hd ha,greenPotential_zero_of_mem_filled hd hKx] at hwPos
      exact lt_irrefl _ hwPos
    have hClose:dist w p<ε := by
      rcases hx.2 with hA'|hB'
      · rw [completed_closedRay_eq] at hA'
        rcases hA' with hb'|⟨t,ht,htx⟩
        · exact (hxNe hb').elim
        · rw [←physicalStrip_as_ray] at htx
          have htx' : physicalStrip hd c (t,A)=x := htx
          have htG:t=greenPotential d c x := by rw [←htx',physicalStrip_green hd hc (q:=(t,A)) ht]
          have ht₁:t<h₁ := by rw [htG];exact hxLow.trans_le (min_le_left _ _)
          have hdist:dist t 0<h₁ := by simpa [Real.dist_eq,abs_of_pos ht] using ht₁
          have e := hlim₁ ht hdist
          rw [htx',hφx] at e
          exact e
      · rw [completed_closedRay_eq] at hB'
        rcases hB' with hb'|⟨t,ht,htx⟩
        · exact (hxNe hb').elim
        · rw [←physicalStrip_as_ray] at htx
          have htx' : physicalStrip hd c (t,B)=x := htx
          have htG:t=greenPotential d c x := by rw [←htx',physicalStrip_green hd hc (q:=(t,B)) ht]
          have ht₂:t<h₂ := by rw [htG];exact hxLow.trans_le (min_le_right _ _)
          have hdist:dist t 0<h₂ := by simpa [Real.dist_eq,abs_of_pos ht] using ht₂
          have e := hlim₂ ht hdist
          rw [htx',hφx,←heq] at e
          exact e
    have ht := dist_triangle z w p
    have hzClose:dist z w<ε:=by rw [dist_comm];exact mem_ball.mp hw.2
    dsimp [ε] at hClose hzClose
    linarith [dist_pos.mpr hzp]
  have e := zero_angle_side hr hp hv hvp.symm hU' hW' hDis' hCover' hCuts hvC u huC hu
  exact hup e

end GeneralMultibrot.ActualHybridAccessSeparation
