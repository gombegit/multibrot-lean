/-
Private general-degree Multibrot.
The physically selected adjacent gap transports to the actual adjacent
model gap carrying its corresponding material piece. There is no
assumption about the angular orientation of the phase map; a forbidden
intrinsic ray in that side would come from the opposite physical side.
-/
module
public import GeneralMultibrot.ActualHybridSectorCorrespondence
public import GeneralMultibrot.ActualShortestPortraitSector

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualHybridSectorTransport GeneralMultibrot.ActualHybridOppositePhaseSeparation
noncomputable section
namespace GeneralMultibrot.ActualHybridSelectedGap
set_option maxHeartbeats 2000000

/-- Exact selected gap, not just adjacency in either orientation.
Every true intrinsic ray in the model open side interval would have a
physical preimage in the opposite open side. A genuine model-ray
witness of the corresponding old little-fill piece lies in the selected
physical side; the true opposite-ray separation contradiction then
proves the intrinsic gap empty. -/
theorem actual_selected_model_sector_has_no_inside_phase {d:ℕ} (hd:2≤d)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {A B P Q:ℝ} (hAB:A<B) (hB1:B<A+1) (hPQ:P<Q) (hQ1:Q<P+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hGap:∀θ∈landingAngles d hd c b,θ∉Ioo A B)
    {K V:Set ℂ} (hK:IsCompact K) (hb:b∈K) (hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V) (hKV:K⊆V)
    {J:ℂ→ℂ} (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hJopen:∀ W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    (hP:P∈landingAngles d hd a (J b)) (hQ:Q∈landingAngles d hd a (J b))
    {p0 q0:ℂ} (hEnds:(p0=phaseAngle P ∧ q0=phaseAngle Q)∨(p0=phaseAngle Q ∧ q0=phaseAngle P))
    (hAP:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 p0))
    (hBQ:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 q0))
    (hOnto:∀ θ∈landingAngles d hd a (J b),∃ φ∈landingAngles d hd c b,
      Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,φ)))) (𝓝[>] 0) (𝓝 (phaseAngle θ)))
    (hPart:
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      let G':=actualClosedRay hd a P (J b)∪actualClosedRay hd a Q (J b)
      let S:=connectedComponentIn G'ᶜ (physicalStrip hd a (1,(P+Q)/2))
      (J '' (K∩U)∩S).Nonempty) :
    ∀ θ∈landingAngles d hd a (J b),θ∉Ioo P Q := by
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  let G':=actualClosedRay hd a P (J b)∪actualClosedRay hd a Q (J b)
  let S:=connectedComponentIn G'ᶜ (physicalStrip hd a (1,(P+Q)/2))
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hPL:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)):=by simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J b)):=by simp only [physicalStrip_eq_angle_ray];exact hQ
  have hLine:CutTopology.Line (filledJuliaSet d c) G b:=actual_closed_pair_line hd hc hAL hBL
  have hCut:K∩G={b}:=by
    ext z;constructor
    · rintro ⟨hzK,hzG⟩
      rw [←hLine.2];exact ⟨hKG hzK,hzG⟩
    · intro hz
      have e:z=b:=hz
      have hz':z∈filledJuliaSet d c∩G:=by rw [hLine.2];exact hz
      exact ⟨e.symm ▸ hb,hz'.2⟩
  obtain ⟨hUo,hWo,_,_,_,hEW⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  obtain ⟨u,hu,γ,hγ,hγLim⟩:=actual_model_piece_witness hd ha hK hb hKV hVo hCut hUo
    (connectedComponentIn_subset _ _) (CutTopology.closure_comp hLine.1 _)
    hJc hJi hJopen hImg hPQ hQ1 hPL hQL hPart
  let N:=phaseAngle '' Ioo P Q
  have hCont:Continuous phaseAngle:=by unfold phaseAngle;fun_prop
  have hNpre:IsPreconnected N:=isPreconnected_Ioo.image _ hCont.continuousOn
  have hNnorm:∀ z∈N,‖z‖=1:=by rintro z ⟨θ,hθ,rfl⟩;exact norm_phaseAngle _
  have hp0:‖p0‖=1:=by rcases hEnds with h|h <;> rw [h.1,norm_phaseAngle]
  have hq0:‖q0‖=1:=by rcases hEnds with h|h <;> rw [h.2,norm_phaseAngle]
  have hNavoid:∀ z∈N,z≠p0∧z≠q0:=by
    rintro z ⟨θ,hθ,rfl⟩
    have hP':phaseAngle θ≠phaseAngle P:=(phaseAngle_ne_of_strict_turn hθ.1 (hθ.2.trans hQ1)).symm
    have hQ':phaseAngle θ≠phaseAngle Q:=phaseAngle_ne_of_strict_turn hθ.2 (by linarith [hθ.1,hQ1])
    rcases hEnds with h|h
    · rw [h.1,h.2];exact ⟨hP',hQ'⟩
    · rw [h.1,h.2];exact ⟨hQ',hP'⟩
  intro θ hθ hθI
  let v:=phaseAngle θ
  have hv:v∈N:=⟨θ,hθI,rfl⟩
  obtain ⟨φ,hφ,hφLim⟩:=hOnto θ hθ
  obtain ⟨j,hj,hj'⟩:=normalize_angle_interval A φ
  let ψ:=φ+(j:ℝ)
  have hψ:ψ∈landingAngles d hd c b:=landingAngles_add_int hφ j
  have hψLim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,ψ)))) (𝓝[>] 0) (𝓝 v):=by
    dsimp [ψ,v]
    simpa only [physical_turn] using hφLim
  have hψA:A<ψ:=lt_of_le_of_ne hj (fun he=>by
    have h':Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 v):=he ▸ hψLim
    exact (hNavoid v hv).1 (tendsto_nhds_unique h' hAP))
  have hBψw:B≤ψ:=le_of_not_gt (fun h=>hGap ψ hψ ⟨hψA,h⟩)
  have hBψ:B<ψ:=lt_of_le_of_ne hBψw (fun he=>by
    have h':Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 v):=he ▸ hψLim
    exact (hNavoid v hv).2 (tendsto_nhds_unique h' hBQ))
  have hψL:Tendsto (fun t=>physicalStrip hd c (t,ψ)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hψ
  have hδ:∀ᶠ t in 𝓝[>] (0:ℝ),physicalStrip hd c (t,ψ)∈V∩W∧physicalStrip hd c (t,ψ)∉K:=by
    filter_upwards [hψL.eventually (hVo.mem_nhds (hKV hb)),self_mem_nhdsWithin] with t ht ht0
    refine ⟨⟨ht,hEW ⟨(t,ψ),⟨ht0,⟨hBψ,hj'⟩⟩,rfl⟩⟩,?_⟩
    intro h
    have hG:=greenPotential_zero_of_mem_filled hd (hKG h)
    rw [physicalStrip_green hd hc (q:=(t,ψ)) ht0] at hG
    exact ht0.ne' hG
  exact opposite_exterior_witnesses_no_connected_intrinsic_arc hd hc ha hAB hB1 hAL hBL
    hK hb hKG hVo hKV hJc hJi hJopen hImg hp0 hq0
    (hNnorm u hu) (hNnorm v hv) hNpre hNnorm hNavoid hu hv hAP hBQ γ
    (fun t=>physicalStrip hd c (t,ψ)) hγ hδ hγLim hψLim

end GeneralMultibrot.ActualHybridSelectedGap
