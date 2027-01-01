/-
Private general-degree Multibrot.
Actual opposite physical accesses remain separated by the transferred
ray pair on the intrinsic circle. No order/orientation of a guessed
tuning map and no locally connected boundary is assumed.
-/
module
public import GeneralMultibrot.ActualHybridContiguousFibers
public import GeneralMultibrot.CanonicalCircularInterval
public import GeneralMultibrot.ActualDynamicalRaySectors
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
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ExternalRaySegmentShrink GeneralMultibrot.ActualCutPointTwoRays
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualHybridOppositePhaseSeparation
open GeneralMultibrot.ActualHybridAccessSeparation
set_option maxHeartbeats 2400000

theorem opposite_exterior_witnesses_no_connected_intrinsic_arc {d:ℕ} (hd:2≤d)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b))
    {K V:Set ℂ} (hK:IsCompact K) (hb:b∈K) (hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V) (hKV:K⊆V)
    {J:ℂ→ℂ} (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hJopen:∀ W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)

    {p q u v:ℂ} (hp:‖p‖=1) (hq:‖q‖=1) (hu:‖u‖=1) (hv:‖v‖=1)
    {M:Set ℂ} (hM:IsPreconnected M) (hMN:∀ z∈M,‖z‖=1)
    (hAvoid:∀ z∈M,z≠p∧z≠q) (huM:u∈M) (hvM:v∈M)
    (hpLim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 p))
    (hqLim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 q))
    (γ δ:ℝ→ℂ)
    (hγ:
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      ∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈V∩U ∧ γ t∉K)
    (hδ:
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
      ∀ᶠ t in 𝓝[>] (0:ℝ),δ t∈V∩W ∧ δ t∉K)
    (hγLim:Tendsto (fun t=>globalPhi d hd a (J (γ t))) (𝓝[>] 0) (𝓝 u))
    (hδLim:Tendsto (fun t=>globalPhi d hd a (J (δ t))) (𝓝[>] 0) (𝓝 v)) :
    False := by
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  obtain ⟨hU,hW,hdis,hcover,_,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  have hUS:U⊆Gᶜ:=connectedComponentIn_subset _ _
  have hWS:W⊆Gᶜ:=connectedComponentIn_subset _ _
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

  have inClosure (S:Set ℂ) {w:ℂ} (hw:‖w‖=1) (η:ℝ→ℂ)
      (hTail:∀ᶠ t in 𝓝[>] (0:ℝ),η t∈V∩S ∧ η t∉K)
      (hLim:Tendsto (fun t=>globalPhi d hd a (J (η t))) (𝓝[>] 0) (𝓝 w)) :
      w∈closure (O∩(globalChi d hd a)⁻¹' (J '' (V∩S))) := by
    apply mem_closure_of_tendsto hLim
    filter_upwards [hTail,hLim.norm.eventually (gt_mem_nhds (hw ▸ hr))] with t ht htN
    have hout:J (η t)∉filledJuliaSet d a := by
      intro hh
      rw [←hImg] at hh
      obtain ⟨z,hz,he⟩:=hh
      exact ht.2 ((hJi (hKV hz) ht.1.1 he) ▸ hz)
    have hDom:(a,J (η t))∈dynamicalDomain d := by
      change greenPotential d a 0<greenPotential d a (J (η t))
      rw [greenPotential_zero_of_mem hd ha]
      exact greenPotential_pos_of_not_mem_filled hd hout
    have hφ:‖globalPhi d hd a (J (η t))‖=Real.exp (greenPotential d a (J (η t))):=
      (globalChart d hd).phi_norm _ hDom
    refine ⟨⟨?_,htN⟩,?_⟩
    · rw [hφ,Real.one_lt_exp_iff]
      exact greenPotential_pos_of_not_mem_filled hd hout
    · change globalChi d hd a (globalPhi d hd a (J (η t)))∈J '' (V∩S)
      rw [show globalChi d hd a (globalPhi d hd a (J (η t)))=J (η t) from (globalChart d hd).chi_phi _ hDom]
      exact mem_image_of_mem J ht.1
  have huC:u∈closure U' := inClosure U hu γ hγ hγLim
  have hvC:v∈closure W' := inClosure W hv δ hδ hδLim
  have hCuts:∀ z∈closure C',‖z‖=1→z=p∨z=q := by
    intro z hz hzN
    by_contra! hzp
    let ε := min (dist z p) (dist z q)/3
    have hε:0<ε := div_pos (lt_min (dist_pos.mpr hzp.1) (dist_pos.mpr hzp.2)) (by norm_num)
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
    have hClose:dist w p<ε∨dist w q<ε := by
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
          exact Or.inl e
      · rw [completed_closedRay_eq] at hB'
        rcases hB' with hb'|⟨t,ht,htx⟩
        · exact (hxNe hb').elim
        · rw [←physicalStrip_as_ray] at htx
          have htx' : physicalStrip hd c (t,B)=x := htx
          have htG:t=greenPotential d c x := by rw [←htx',physicalStrip_green hd hc (q:=(t,B)) ht]
          have ht₂:t<h₂ := by rw [htG];exact hxLow.trans_le (min_le_right _ _)
          have hdist:dist t 0<h₂ := by simpa [Real.dist_eq,abs_of_pos ht] using ht₂
          have e := hlim₂ ht hdist
          rw [htx',hφx] at e
          exact Or.inr e
    have ht := dist_triangle z w p
    have hzClose:dist z w<ε:=by rw [dist_comm];exact mem_ball.mp hw.2
    have h1:ε≤dist z p/3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2:ε≤dist z q/3 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    rcases hClose with hClose|hClose
    · linarith [dist_pos.mpr hzp.1]
    · linarith [dist_triangle z w q,dist_pos.mpr hzp.2]
  have hMC:Disjoint M (closure C'):=disjoint_left.2 fun z hz hzC=>
    (hCuts z hzC (hMN z hz)).elim (hAvoid z hz).1 (hAvoid z hz).2
  have e:=circular_interval_label hr hU' hW' hDis' hCover' hM hMN hMC ⟨huM,huC⟩ hvM
  exact e.2 hvC


/-- Four opposite physical ray tails: their intrinsic directions cannot
be joined inside a connected arc avoiding the two separating directions. -/
theorem opposite_rays_no_connected_intrinsic_arc {d:ℕ} (hd:2≤d)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {A B C D:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hC:C∈Ioo A B) (hD:D∈Ioo B (A+1))
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b))
    (hC':Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>] 0) (𝓝 b))
    (hD':Tendsto (fun t=>physicalStrip hd c (t,D)) (𝓝[>] 0) (𝓝 b))
    {K V:Set ℂ} (hK:IsCompact K) (hb:b∈K) (hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V) (hKV:K⊆V)
    {J:ℂ→ℂ} (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hJopen:∀ W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    {p q u v:ℂ} (hp:‖p‖=1) (hq:‖q‖=1) (hu:‖u‖=1) (hv:‖v‖=1)
    {M:Set ℂ} (hM:IsPreconnected M) (hMN:∀ z∈M,‖z‖=1)
    (hAvoid:∀ z∈M,z≠p∧z≠q) (huM:u∈M) (hvM:v∈M)
    (hpA:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 p))
    (hpB:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 q))
    (huC:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,C)))) (𝓝[>] 0) (𝓝 u))
    (hvD:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,D)))) (𝓝[>] 0) (𝓝 v)) :
    False := by
  obtain ⟨_,_,_,_,hCU,hDW⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  refine opposite_exterior_witnesses_no_connected_intrinsic_arc hd hc ha hAB hB1 hA hB
    hK hb hKG hVo hKV hJc hJi hJopen hImg hp hq hu hv hM hMN hAvoid huM hvM hpA hpB
    (fun t=>physicalStrip hd c (t,C)) (fun t=>physicalStrip hd c (t,D)) ?_ ?_ huC hvD
  · filter_upwards [hC'.eventually (hVo.mem_nhds (hKV hb)),self_mem_nhdsWithin] with t ht ht0
    refine ⟨⟨ht,hCU ⟨(t,C),⟨ht0,hC⟩,rfl⟩⟩,?_⟩
    intro hK0
    apply (show _∉filledJuliaSet d c from ?_) (hKG hK0)
    simpa [physicalStrip_as_ray] using ray_not_mem_filledJulia hd (globalChart d hd) hc
      (u:=stripExp (0,C)) (by simp [stripExp_norm]) ht0
  · filter_upwards [hD'.eventually (hVo.mem_nhds (hKV hb)),self_mem_nhdsWithin] with t ht ht0
    refine ⟨⟨ht,hDW ⟨(t,D),⟨ht0,hD⟩,rfl⟩⟩,?_⟩
    intro hK0
    apply (show _∉filledJuliaSet d c from ?_) (hKG hK0)
    simpa [physicalStrip_as_ray] using ray_not_mem_filledJulia hd (globalChart d hd) hc
      (u:=stripExp (0,D)) (by simp [stripExp_norm]) ht0

end GeneralMultibrot.ActualHybridOppositePhaseSeparation
