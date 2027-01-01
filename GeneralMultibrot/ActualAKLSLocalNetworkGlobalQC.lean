/- Globalize a finite actual local comparison around a connected
compact marking network whose outer annulus already carries the
canonical external chart. All missing components lie inside its
actual filled hull. MRMT straightens the finite local coefficients;
the actual finite analytic hole filling then gives a global QC map
preserving every given network germ and all outside-hull values. -/
module
public import GeneralMultibrot.ActualAKLSFiniteLocalQCStraightener
public import GeneralMultibrot.ActualAKLSFiniteAnalyticHoleFill

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open TauCeti GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSFiniteLocalQCStraightener
open GeneralMultibrot.ActualAKLSPhysicalHoleCharts GeneralMultibrot.ActualAKLSFiniteAnalyticHoleFill
open GeneralMultibrot.ActualAKLSContactContourNesting
namespace GeneralMultibrot.ActualAKLSLocalNetworkGlobalQC
set_option maxHeartbeats 5000000

lemma actual_homeomorph_image_filledHull (E:ℂ≃ₜℂ){K:Set ℂ}:
    E '' filledHull K=filledHull (E '' K):=by
  have hB(S:Set ℂ)(hS:IsBounded S):IsBounded (E '' S):=
    ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hS.closure).image E.continuous).isBounded.subset
      (image_mono subset_closure)
  have hB'(S:Set ℂ)(hS:IsBounded S):IsBounded (E.symm '' S):=
    ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hS.closure).image E.symm.continuous).isBounded.subset
      (image_mono subset_closure)
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    by_cases he:w∈K
    · exact subset_filledHull (mem_image_of_mem _ he)
    · have hC:=hB _ (mem_filledHull_iff.1 hw)
      rw [E.image_connectedComponentIn he,E.image_compl] at hC
      exact mem_filledHull_iff.2 hC
  · intro hz
    obtain ⟨w,rfl⟩:=E.surjective z
    refine ⟨w,?_,rfl⟩
    by_cases he:w∈K
    · exact subset_filledHull he
    · have hC:=hB' _ (mem_filledHull_iff.1 hz)
      have hEq:(E '' K)ᶜ=E '' Kᶜ:=(E.image_compl _).symm
      rw [hEq,←E.image_connectedComponentIn he,←image_comp] at hC
      have hId:E.symm∘E=id:=by funext z;exact E.symm_apply_apply z
      rw [hId,image_id] at hC
      exact mem_filledHull_iff.2 hC

lemma actual_homeomorph_far_inverse (E:ℂ≃ₜℂ):
    ∀R:ℝ,∃S:ℝ,∀z:ℂ,S<‖z‖→R<‖E.symm z‖:=by
  intro R
  have hK:IsCompact (E '' closedBall (0:ℂ) R):=(isCompact_closedBall _ _).image E.continuous
  obtain ⟨S,hS⟩:=hK.isBounded.subset_closedBall (0:ℂ)
  refine ⟨S,?_⟩
  intro z hz
  by_contra hn
  have he:E.symm z∈closedBall (0:ℂ) R:=mem_closedBall_zero_iff.2 (le_of_not_gt hn)
  exact hz.not_ge (mem_closedBall_zero_iff.1 (hS ⟨E.symm z,he,E.apply_symm_apply z⟩))

theorem actual_global_QC_of_local_network_germs {ι:Type*}[Fintype ι]
    (V:ι→Set ℂ)(F:ι→ℂ→ℂ)(β:ι→NoWanderingDomains.BeltramiCoeff)
    (hV:∀i,IsOpen (V i))(hQC:∀i,NoWanderingDomains.IsQCAnalytic (F i) (β i))
    {H:ℂ→ℂ}(hHF:∀i,EqOn H (F i) (V i))
    {R k:ℝ}(hk0:0≤k)(hk:k<1)(hB:∀i,(β i).normInf≤k)
    (hBound:(⋃i,V i)⊆closedBall (0:ℂ) R)
    {W C:Set ℂ}(hW:IsOpen W)(hWanalytic:DifferentiableOn ℂ H W)
    (hJi:InjOn H ((⋃i,V i)∪W))
    (hC:IsCompact C)(hConn:IsConnected C)(hCO:C⊆(⋃i,V i)∪W)
    (hMissing:IsCompact (((⋃i,V i)∪W)ᶜ))
    (hHull:((⋃i,V i)∪W)ᶜ⊆filledHull C)
    (hFar:∀R:ℝ,∃S:ℝ,∀z:ℂ,S<‖z‖→R<‖H z‖):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧
      (∀z∈C,G=ᶠ[𝓝 z]H)∧EqOn G H (filledHull C)ᶜ:=by
  obtain ⟨E,bE,hE,hJ,_⟩:=actual_finite_local_QC_straightener V F β hV hQC hHF hk0 hk hB hBound hW hWanalytic
  let O:=(⋃i,V i)∪W
  let C':=E '' C
  let O':=E '' O
  let J:=H∘E.symm
  have hOo:IsOpen O:=(isOpen_iUnion hV).union hW
  have hO':IsOpen O':=E.isOpenMap _ hOo
  have hC':IsCompact C':=hC.image E.continuous
  have hC'con:IsConnected C':=hConn.image _ E.continuous.continuousOn
  have hC'O':C'⊆O':=image_mono hCO
  have hMiss':IsCompact O'ᶜ:=by
    change IsCompact ((E '' O)ᶜ)
    rw [←E.image_compl]
    exact hMissing.image E.continuous
  have hHull':O'ᶜ⊆filledHull C':=by
    change (E '' O)ᶜ⊆filledHull (E '' C)
    rw [←E.image_compl,←actual_homeomorph_image_filledHull E]
    exact image_mono hHull
  have hJin:InjOn J O':=hJi.comp E.symm.injective.injOn
    (by rintro _ ⟨z,hz,rfl⟩;rw [E.symm_apply_apply];exact hz)
  have hJfar:∀R:ℝ,∃S,∀z:ℂ,S<‖z‖→R<‖J z‖:=by
    intro R
    obtain ⟨T,hT⟩:=hFar R
    obtain ⟨S,hS⟩:=actual_homeomorph_far_inverse E T
    exact ⟨S,fun z hz=>hT _ (hS _ hz)⟩
  obtain ⟨m,P,hPair,hDis,hCov,hOuter⟩:=actual_finite_physical_hole_charts hC' hC'con hO' hC'O' hMiss' hHull'
  obtain ⟨F',bF,hF,hOut,hGerm,_⟩:=actual_finite_analytic_hole_fill hO' hC'O' P hPair hCov hOuter hJ hJin hJfar
  obtain ⟨bG,hG⟩:=qc_comp hF hE
  let G:=F'∘E
  refine ⟨G,bG,hG,?_,?_⟩
  · intro z hz
    have h:=hGerm (E z) (mem_image_of_mem _ hz)
    have hT:Tendsto E (𝓝 z) (𝓝 (E z)):=E.continuous.continuousAt.tendsto
    filter_upwards [h.comp_tendsto hT] with w hw
    change F' (E w)=H w
    change F' (E w)=H (E.symm (E w)) at hw
    simpa only [E.symm_apply_apply] using hw
  · intro z hz
    have hz':E z∉filledHull C':=by
      change E z∉filledHull (E '' C)
      rw [←actual_homeomorph_image_filledHull E]
      rintro ⟨w,hw,he⟩
      exact hz (E.injective he ▸ hw)
    have he:E z∈(⋃i,closedDisk (P i).A)ᶜ:=by
      intro he
      obtain ⟨i,hi⟩:=mem_iUnion.1 he
      have hv: E z∈(P i).V:=(P i).hClosed hi
      obtain ⟨p,hp,hV⟩:=(P i).hV
      have hHullP:p∈filledHull C':=hHull' hp
      exact hz' ((mem_filledHull_iff_of_mem_connectedComponentIn (hV ▸ hv)).2 hHullP)
    change F' (E z)=H z
    rw [hOut he];change H (E.symm (E z))=H z;rw [E.symm_apply_apply]

end GeneralMultibrot.ActualAKLSLocalNetworkGlobalQC
