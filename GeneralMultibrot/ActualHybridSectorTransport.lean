/-
Private general-degree Multibrot.
Exact little-filled-set sector correspondence under a true open hybrid
chart with full actual transferred ray limits. Distinct model endpoint
phases and genuine nonempty physical pieces identify the two sides,
including the characteristic side through its marked critical value.
No assumed extension of external Böttcher maps to non-LC boundaries.
-/
module
public import GeneralMultibrot.ActualHybridOppositePhaseSeparation
public import GeneralMultibrot.ActualInverseSectorExact

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCutPointTwoRays GeneralMultibrot.ActualInverseSectorExact
open GeneralMultibrot.ActualHybridOppositePhaseSeparation
noncomputable section
namespace GeneralMultibrot.ActualHybridSectorTransport
set_option maxHeartbeats 2400000

/-- Relative closedness of the actual side piece after adjoining its
sole possible cut point. -/
theorem side_piece_closed_with_mark {K G U:Set ℂ} {b:ℂ} (hK:IsClosed K)
    (hCut:K∩G={b}) (hCl:closure U⊆U∪G) :
    IsClosed ((K∩U)∪{b}) := by
  have e:(K∩U)∪{b}=(K∩closure U)∪{b}:=by
    ext z;constructor
    · rintro (h|h)
      · exact Or.inl ⟨h.1,subset_closure h.2⟩
      · exact Or.inr h
    · rintro (h|h)
      · rcases hCl h.2 with hz|hz
        · exact Or.inl ⟨h.1,hz⟩
        · exact Or.inr (by rw [←hCut];exact ⟨h.1,hz⟩)
      · exact Or.inr h
  rw [e]
  exact (hK.inter isClosed_closure).union isClosed_singleton

/-- Any nonempty intersection of a mapped physical little-fill side
with a model side contains a true external ray landing there. Pull
its tail back through the actual chart (no exterior global-ray
assumption on the inverse curve); its intrinsic phase belongs to the
genuine angular interval of the model sector. -/
theorem actual_model_piece_witness {d:ℕ} (hd:2≤d) {a:ℂ}
    (ha:a∈multibrotSet d) {K V G U:Set ℂ} {b:ℂ}
    (hK:IsCompact K) (hb:b∈K) (hKV:K⊆V) (hVo:IsOpen V)
    (hCut:K∩G={b}) (hU:IsOpen U) (hUG:U⊆Gᶜ) (hCl:closure U⊆U∪G)
    {J:ℂ→ℂ} (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hJopen:∀ W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    {P Q:ℝ} (hPQ:P<Q) (hQ1:Q<P+1)
    (hP:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)))
    (hQ:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J b)))
    (hPart:((J '' (K∩U))∩connectedComponentIn
      (actualClosedRay hd a P (J b)∪actualClosedRay hd a Q (J b))ᶜ
      (physicalStrip hd a (1,(P+Q)/2))).Nonempty) :
    ∃ u∈phaseAngle '' Ioo P Q,∃ γ:ℝ→ℂ,
      (∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈V∩U ∧ γ t∉K) ∧
      Tendsto (fun t=>globalPhi d hd a (J (γ t))) (𝓝[>] 0) (𝓝 u) := by
  let M:=filledJuliaSet d a
  let G':=actualClosedRay hd a P (J b)∪actualClosedRay hd a Q (J b)
  let S:=connectedComponentIn (G')ᶜ (physicalStrip hd a (1,(P+Q)/2))
  let E:=J '' (K∩U)
  let D:=E∩S
  have hLine:CutTopology.Line M G' (J b):=actual_closed_pair_line hd ha hP hQ
  have hSo:IsOpen S:=hLine.1.isOpen_compl.connectedComponentIn
  have hE:E⊆M:=by change J '' (K∩U)⊆filledJuliaSet d a;rw [←hImg];exact image_mono inter_subset_left
  have hDE:D⊆M:=inter_subset_left.trans hE
  have hbG:b∈G:=by
    have e:b∈({b}:Set ℂ):=rfl
    rw [←hCut] at e
    exact e.2
  have hbE:J b∉E:=by
    rintro ⟨z,hz,he⟩
    have hzb:=hJi (hKV hz.1) (hKV hb) he
    exact hUG hz.2 (hzb.symm ▸ hbG)
  have hbD:J b∉D:=fun h=>hbE h.1
  have hEClosed:IsClosed (E∪{J b}):=by
    have hsrc:IsClosed ((K∩U)∪{b}):=side_piece_closed_with_mark hK.isClosed hCut hCl
    have hC:IsCompact ((K∩U)∪{b}):=hK.of_isClosed_subset hsrc
      (union_subset inter_subset_left (singleton_subset_iff.mpr hb))
    change IsClosed ((J '' (K∩U)) ∪ {J b})
    rw [←image_singleton,←image_union]
    exact (hC.image_of_continuousOn (hJc.mono
      (union_subset (inter_subset_left.trans hKV) (singleton_subset_iff.mpr (hKV hb))))).isClosed
  have hSClosed:IsClosed ((M∩S)∪{J b}):=side_piece_closed_with_mark
    (isClosed_filledJuliaSet hd a) hLine.2 (CutTopology.closure_comp hLine.1 _)
  have hDC:IsClosed (D∪{J b}):=by
    have e:D∪{J b}=(E∪{J b})∩((M∩S)∪{J b}):=by
      ext z;constructor
      · rintro (h|h)
        · exact ⟨Or.inl h.1,Or.inl ⟨hE h.1,h.2⟩⟩
        · exact ⟨Or.inr h,Or.inr h⟩
      · rintro ⟨(h|h),(h'|h')⟩
        · exact Or.inl ⟨h,h'.2⟩
        · exact Or.inr h'
        · exact Or.inr h
        · exact Or.inr h
    rw [e]
    exact hEClosed.inter hSClosed
  have hME:M\E=J '' (K\U):=by
    change filledJuliaSet d a\(J '' (K∩U))=J '' (K\U)
    rw [←hImg]
    ext y;constructor
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      exact ⟨z,⟨hz,fun h=>hy ⟨z,⟨hz,h⟩,rfl⟩⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨⟨z,hz.1,rfl⟩,?_⟩
      rintro ⟨w,hw,he⟩
      exact hz.2 ((hJi (hKV hw.1) (hKV hz.1) he) ▸ hw.2)
  have hMEClosed:IsClosed (M\E):=by
    rw [hME]
    exact ((hK.diff hU).image_of_continuousOn (hJc.mono (sdiff_subset.trans hKV))).isClosed
  have hMDC:IsClosed (M\D):=by
    have e:M\D=(M\E)∪(M\S):=by
      ext z
      change (z∈M ∧ ¬(z∈E∧z∈S)) ↔ (z∈M∧z∉E)∨(z∈M∧z∉S)
      tauto
    rw [e]
    exact hMEClosed.union ((isClosed_filledJuliaSet hd a).sdiff hSo)
  obtain ⟨y,hy,θ,hθ⟩:=any_piece_contains_landed_ray hd ha hDE hbD hDC hMDC hPart
  let u:=phaseAngle θ
  let ray:ℝ→ℂ:=rayPt (fun p=>globalChi d hd p.1 p.2) a u
  have hu:‖u‖=1:=norm_phaseAngle θ
  have hLand:Tendsto ray (𝓝[>] 0) (𝓝 y):=hθ
  have hyU:y∈J '' (V∩U):=image_mono (inter_subset_inter_left _ hKV) hy.1
  have hTail:∀ᶠ t in 𝓝[>] (0:ℝ),ray t∈J '' (V∩U):=
    hLand.eventually ((hJopen _ (hVo.inter hU) inter_subset_left).mem_nhds hyU)
  have hTailS:∀ᶠ t in 𝓝[>] (0:ℝ),ray t∈S:=hLand.eventually (hSo.mem_nhds hy.2)
  obtain ⟨t,ht,htS⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and hTailS).exists
  have htG:0<greenPotential d a (ray t):=by dsimp [ray];rw [ray_green hd (globalChart d hd) ha hu ht];exact ht
  obtain ⟨w,hw,he⟩:=(exterior_mem_sector_iff hd ha hPQ hQ1 hP hQ htG).1 htS
  have hGreen:=congrArg (greenPotential d a) he
  change greenPotential d a (physicalStrip hd a w)=greenPotential d a (ray t) at hGreen
  rw [physicalStrip_green hd ha hw.1,show greenPotential d a (ray t)=t from ray_green hd (globalChart d hd) ha hu ht] at hGreen
  have hAngle:phaseAngle w.2=u:=by
    have hφ:=congrArg (globalPhi d hd a) he
    change globalPhi d hd a (physicalStrip hd a w)=globalPhi d hd a (ray t) at hφ
    rw [show physicalStrip hd a w=rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle w.2) w.1 from physicalStrip_eq_angle_ray hd a w.2 w.1,
      ray_phi hd (globalChart d hd) ha (norm_phaseAngle _) hw.1,show globalPhi d hd a (ray t)=(Real.exp t:ℂ)*u from ray_phi hd (globalChart d hd) ha hu ht,hGreen] at hφ
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hφ
  classical
  let γ:ℝ→ℂ:=fun t=>if h:ray t∈J '' (V∩U) then Classical.choose h else b
  have hγData:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈V∩U∧J (γ t)=ray t:=by
    filter_upwards [hTail] with t ht
    dsimp [γ]
    rw [dif_pos ht]
    exact Classical.choose_spec ht
  refine ⟨u,⟨w.2,hw.2,hAngle⟩,γ,?_,?_⟩
  · filter_upwards [hγData,self_mem_nhdsWithin] with t ht ht0
    refine ⟨ht.1,?_⟩
    intro hK0
    have hRayK:J (γ t)∈filledJuliaSet d a:=by rw [←hImg];exact mem_image_of_mem _ hK0
    rw [ht.2] at hRayK
    exact ray_not_mem_filledJulia hd (globalChart d hd) ha hu ht0 hRayK
  · have hLim:Tendsto (fun t:ℝ=>(Real.exp t:ℂ)*u) (𝓝[>] 0) (𝓝 u):=by
      have hCont:Continuous (fun t:ℝ=>(Real.exp t:ℂ)*u):=by fun_prop
      simpa using (hCont.tendsto 0).mono_left nhdsWithin_le_nhds
    apply hLim.congr'
    filter_upwards [hγData,self_mem_nhdsWithin] with t ht ht0
    rw [ht.2]
    exact (ray_phi hd (globalChart d hd) ha hu ht0).symm

end GeneralMultibrot.ActualHybridSectorTransport
