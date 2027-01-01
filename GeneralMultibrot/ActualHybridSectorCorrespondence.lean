/-
Private general-degree Multibrot.
Exact equality of the two little-fill side pieces under the genuine
local hybrid chart. In particular the side carrying the actual local
critical value transfers to the model characteristic-value side.
The model-side orientation is selected by actual material, not by a
formal arbitrariness of angle coordinates.
-/
module
public import GeneralMultibrot.ActualHybridSectorTransport
public import GeneralMultibrot.ActualPhaseAdjacencyCore

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualHybridSectorTransport GeneralMultibrot.ActualHybridOppositePhaseSeparation
open GeneralMultibrot.ActualOldCriticalGate
noncomputable section
namespace GeneralMultibrot.ActualHybridSectorCorrespondence
set_option maxHeartbeats 2400000

/-- Exact correspondence of both material side pieces. The only
geometric nontriviality premise is that each physical side contains
some portion of the chosen little filled set. Actual open hybrid chart
and full transferred access phase limits suffice. -/
theorem actual_hybrid_sector_correspondence {d:ℕ} (hd:2≤d)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {A B P Q:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hPQ:P<Q) (hQ1:Q<P+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b))
    {K V:Set ℂ} (hK:IsCompact K) (hb:b∈K) (hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V) (hKV:K⊆V)
    {J:ℂ→ℂ} (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hJopen:∀ W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    (hP:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)))
    (hQ:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J b)))
    (hAP:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P)))
    (hBQ:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))
    (hPhysical:
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
      (K∩U).Nonempty ∧ (K∩W).Nonempty) :
    let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
    let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
    let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
    let G':=actualClosedRay hd a P (J b)∪actualClosedRay hd a Q (J b)
    let S:=connectedComponentIn (G')ᶜ (physicalStrip hd a (1,(P+Q)/2))
    let T:=connectedComponentIn (G')ᶜ (physicalStrip hd a (1,(Q+P+1)/2))
    let M:=filledJuliaSet d a
    (J '' (K∩U)=M∩S ∧ J '' (K∩W)=M∩T)∨
      (J '' (K∩U)=M∩T ∧ J '' (K∩W)=M∩S) := by
  dsimp only
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  let G':=actualClosedRay hd a P (J b)∪actualClosedRay hd a Q (J b)
  let S:=connectedComponentIn (G')ᶜ (physicalStrip hd a (1,(P+Q)/2))
  let T:=connectedComponentIn (G')ᶜ (physicalStrip hd a (1,(Q+P+1)/2))
  let M:=filledJuliaSet d a
  let E:=J '' (K∩U)
  let L:=J '' (K∩W)
  have hG:CutTopology.Line (filledJuliaSet d c) G b:=actual_closed_pair_line hd hc hA hB
  have hG':CutTopology.Line M G' (J b):=actual_closed_pair_line hd ha hP hQ
  have hCut:K∩G={b}:=by
    ext z;constructor
    · rintro ⟨hzK,hzG⟩
      rw [←hG.2]
      exact ⟨hKG hzK,hzG⟩
    · intro hz
      have hz':z∈filledJuliaSet d c∩G:=by rw [hG.2];exact hz
      have e:z=b:=hz
      exact ⟨e.symm ▸ hb,hz'.2⟩
  have hbG:b∈G:=by have e:b∈({b}:Set ℂ):=rfl;rw [←hCut] at e;exact e.2
  obtain ⟨hUo,hWo,hUW,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  obtain ⟨hSo,hTo,hST,hCov',_,_⟩:=dynamical_ray_pair_two_components hd ha hPQ hQ1 hP hQ
  have hUG:U⊆Gᶜ:=connectedComponentIn_subset _ _
  have hWG:W⊆Gᶜ:=connectedComponentIn_subset _ _
  have hE:E⊆M:=by change J '' (K∩U)⊆filledJuliaSet d a;rw [←hImg];exact image_mono inter_subset_left
  have hL:L⊆M:=by change J '' (K∩W)⊆filledJuliaSet d a;rw [←hImg];exact image_mono inter_subset_left
  have hEb:J b∉E:=by
    rintro ⟨z,hz,he⟩
    exact hUG hz.2 ((hJi (hKV hz.1) (hKV hb) he).symm ▸ hbG)
  have hLb:J b∉L:=by
    rintro ⟨z,hz,he⟩
    exact hWG hz.2 ((hJi (hKV hz.1) (hKV hb) he).symm ▸ hbG)
  have hEC:E⊆S∪T:=by
    intro z hz
    change S∪T=G'ᶜ at hCov'
    rw [hCov']
    intro he
    have e:z∈M∩G':=⟨hE hz,he⟩
    rw [hG'.2] at e
    exact hEb ((show z=J b from e) ▸ hz)
  have hLC:L⊆S∪T:=by
    intro z hz
    change S∪T=G'ᶜ at hCov'
    rw [hCov']
    intro he
    have e:z∈M∩G':=⟨hL hz,he⟩
    rw [hG'.2] at e
    exact hLb ((show z=J b from e) ▸ hz)
  have hBoth:E.Nonempty ∧ L.Nonempty:=⟨hPhysical.1.image J,hPhysical.2.image J⟩
  have hArcNoShare (p q:ℝ) (hpq:p<q) (hq1:q<p+1)
      (hp:Tendsto (fun t=>physicalStrip hd a (t,p)) (𝓝[>] 0) (𝓝 (J b)))
      (hq:Tendsto (fun t=>physicalStrip hd a (t,q)) (𝓝[>] 0) (𝓝 (J b)))
      (hEnds:(phaseAngle p=phaseAngle P ∧ phaseAngle q=phaseAngle Q)∨
        (phaseAngle p=phaseAngle Q ∧ phaseAngle q=phaseAngle P)) :
      let I:=connectedComponentIn (actualClosedRay hd a p (J b)∪actualClosedRay hd a q (J b))ᶜ
        (physicalStrip hd a (1,(p+q)/2))
      ¬((E∩I).Nonempty ∧ (L∩I).Nonempty) := by
    dsimp only
    intro hh
    obtain ⟨u,hu,γ,hγ,hγLim⟩:=actual_model_piece_witness hd ha hK hb hKV hVo hCut hUo hUG
      (CutTopology.closure_comp hG.1 _) hJc hJi hJopen hImg hpq hq1 hp hq hh.1
    obtain ⟨v,hv,δ,hδ,hδLim⟩:=actual_model_piece_witness hd ha hK hb hKV hVo hCut hWo hWG
      (CutTopology.closure_comp hG.1 _) hJc hJi hJopen hImg hpq hq1 hp hq hh.2
    let N:=phaseAngle '' Ioo p q
    have hCont:Continuous phaseAngle:=by unfold phaseAngle;fun_prop
    have hNpre:IsPreconnected N:=isPreconnected_Ioo.image _ hCont.continuousOn
    have hNnorm:∀ z∈N,‖z‖=1:=by rintro z ⟨θ,hθ,rfl⟩;exact norm_phaseAngle _
    have hNavoid:∀ z∈N,z≠phaseAngle P∧z≠phaseAngle Q:=by
      rintro z ⟨θ,hθ,rfl⟩
      have hNp:phaseAngle θ≠phaseAngle p:=(phaseAngle_ne_of_strict_turn hθ.1 (hθ.2.trans hq1)).symm
      have hNq:phaseAngle θ≠phaseAngle q:=phaseAngle_ne_of_strict_turn hθ.2 (by linarith [hθ.1,hq1])
      rcases hEnds with hh|hh
      · exact ⟨hh.1 ▸ hNp,hh.2 ▸ hNq⟩
      · exact ⟨hh.2 ▸ hNq,hh.1 ▸ hNp⟩
    exact opposite_exterior_witnesses_no_connected_intrinsic_arc hd hc ha hAB hB1 hA hB hK hb hKG
      hVo hKV hJc hJi hJopen hImg (norm_phaseAngle P) (norm_phaseAngle Q) (hNnorm u hu)
      (hNnorm v hv) hNpre hNnorm hNavoid hu hv hAP hBQ γ δ hγ hδ hγLim hδLim
  have hNoS:¬((E∩S).Nonempty∧(L∩S).Nonempty):=hArcNoShare P Q hPQ hQ1 hP hQ (Or.inl ⟨rfl,rfl⟩)
  have hP1:Tendsto (fun t=>physicalStrip hd a (t,P+1)) (𝓝[>] 0) (𝓝 (J b)):=by
    simpa only [physicalStrip_eq_angle_ray,show phaseAngle (P+1)=phaseAngle P by simpa using phaseAngle_add_int P 1] using
      (show Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)) from hP)
  have hTpair:actualClosedRay hd a Q (J b)∪actualClosedRay hd a (P+1) (J b)=G':=by
    rw [closedRay_phase_eq,closedRay_phase_eq,show phaseAngle (P+1)=phaseAngle P by simpa using phaseAngle_add_int P 1,union_comm]
    dsimp [G']
    rw [closedRay_phase_eq,closedRay_phase_eq]
  have hNoT:¬((E∩T).Nonempty∧(L∩T).Nonempty):=by
    have he:=hArcNoShare Q (P+1) hQ1 (by linarith:P+1<Q+1) hQ hP1
      (Or.inr ⟨rfl,by simpa using phaseAngle_add_int P 1⟩)
    change ¬((E∩connectedComponentIn (actualClosedRay hd a Q (J b)∪actualClosedRay hd a (P+1) (J b))ᶜ
      (physicalStrip hd a (1,(Q+(P+1))/2))).Nonempty∧
      (L∩connectedComponentIn (actualClosedRay hd a Q (J b)∪actualClosedRay hd a (P+1) (J b))ᶜ
      (physicalStrip hd a (1,(Q+(P+1))/2))).Nonempty) at he
    rw [hTpair,show (Q+(P+1))/2=(Q+P+1)/2 by ring] at he
    exact he
  have hELcov:E∪L=M\{J b}:=by
    ext z;constructor
    · rintro (hz|hz)
      · exact ⟨hE hz,fun he=>hEb (he ▸ hz)⟩
      · exact ⟨hL hz,fun he=>hLb (he ▸ hz)⟩
    · rintro ⟨hzM,hzNb⟩
      have hzM':z∈J '' K:=by rw [hImg];exact hzM
      obtain ⟨x,hx,he⟩:=hzM'
      have hxN:x∉G:=by
        intro h
        have e:x∈K∩G:=⟨hx,h⟩
        rw [hCut] at e
        exact hzNb (by rw [←he,show x=b from e];rfl)
      have hUW:x∈U∪W:=by change U∪W=Gᶜ at hCov;rw [hCov];exact hxN
      rcases hUW with h|h
      · exact Or.inl ⟨x,⟨hx,h⟩,he⟩
      · exact Or.inr ⟨x,⟨hx,h⟩,he⟩
  have hNbST:{J b}⊆G':=by
    apply singleton_subset_iff.2
    exact Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hUSwap (hES:E⊆S) (hLT:L⊆T) :
      E=M∩S ∧ L=M∩T := by
    refine ⟨subset_antisymm (fun z hz=>⟨hE hz,hES hz⟩) ?_,
      subset_antisymm (fun z hz=>⟨hL hz,hLT hz⟩) ?_⟩
    · intro z hz
      have hzM:z∈M\{J b}:=⟨hz.1,fun h=>connectedComponentIn_subset _ _ hz.2 (hNbST h)⟩
      rw [←hELcov] at hzM
      exact hzM.resolve_right (fun h=>disjoint_left.1 hST hz.2 (hLT h))
    · intro z hz
      have hzM:z∈M\{J b}:=⟨hz.1,fun h=>connectedComponentIn_subset _ _ hz.2 (hNbST h)⟩
      rw [←hELcov] at hzM
      exact hzM.resolve_left (fun h=>disjoint_left.1 hST (hES h) hz.2)
  have hTSwap (hET:E⊆T) (hLS:L⊆S) :
      E=M∩T ∧ L=M∩S := by
    refine ⟨subset_antisymm (fun z hz=>⟨hE hz,hET hz⟩) ?_,
      subset_antisymm (fun z hz=>⟨hL hz,hLS hz⟩) ?_⟩
    · intro z hz
      have hzM:z∈M\{J b}:=⟨hz.1,fun h=>connectedComponentIn_subset _ _ hz.2 (hNbST h)⟩
      rw [←hELcov] at hzM
      exact hzM.resolve_right (fun h=>disjoint_left.1 hST (hLS h) hz.2)
    · intro z hz
      have hzM:z∈M\{J b}:=⟨hz.1,fun h=>connectedComponentIn_subset _ _ hz.2 (hNbST h)⟩
      rw [←hELcov] at hzM
      exact hzM.resolve_left (fun h=>disjoint_left.1 hST hz.2 (hET h))
  obtain ⟨z,hz⟩:=hBoth.1
  rcases hEC hz with hzS|hzT
  · have hLT:L⊆T:=fun y hy=>(hLC hy).resolve_left (fun hyS=>hNoS ⟨⟨z,hz,hzS⟩,⟨y,hy,hyS⟩⟩)
    obtain ⟨w,hw⟩:=hBoth.2
    have hES:E⊆S:=fun y hy=>(hEC hy).resolve_right (fun hyT=>hNoT ⟨⟨y,hy,hyT⟩,⟨w,hw,hLT hw⟩⟩)
    exact Or.inl (hUSwap hES hLT)
  · have hLS:L⊆S:=fun y hy=>(hLC hy).resolve_right (fun hyT=>hNoT ⟨⟨z,hz,hzT⟩,⟨y,hy,hyT⟩⟩)
    obtain ⟨w,hw⟩:=hBoth.2
    have hET:E⊆T:=fun y hy=>(hEC hy).resolve_left (fun hyS=>hNoS ⟨⟨y,hy,hyS⟩,⟨w,hw,hLS hw⟩⟩)
    exact Or.inr (hTSwap hET hLS)

end GeneralMultibrot.ActualHybridSectorCorrespondence
