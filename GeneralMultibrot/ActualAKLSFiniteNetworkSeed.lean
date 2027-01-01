/- Final finite compact-chart seed construction. The exterior
analytic chart is a separate member of the finite compact family,
then extended over its whole unbounded high region. The other
source and image chart neighborhoods are kept strictly below
that region, ensuring global injectivity before finite-hole fill. -/
module
public import GeneralMultibrot.ActualAKLSLocalNetworkGlobalQC
public import GeneralMultibrot.ActualAKLSFiniteCompactGermGlue

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open TauCeti GeneralMultibrot.ActualAKLSFiniteCompactGermGlue
open GeneralMultibrot.ActualAKLSLocalNetworkGlobalQC
namespace GeneralMultibrot.ActualAKLSFiniteNetworkSeed
set_option maxHeartbeats 5500000

theorem actual_finite_compact_network_seed {ι:Type*}[Fintype ι]
    (K U:Option ι→Set ℂ)(F:Option ι→ℂ→ℂ)
    (β:ι→NoWanderingDomains.BeltramiCoeff)
    (hK:∀i,IsCompact (K i))(hU:∀i,IsOpen (U i))(hKU:∀i,K i⊆U i)
    (hCont:∀i,ContinuousOn (F i) (U i))(hInj:∀i,InjOn (F i) (U i))
    (hQC:∀i,NoWanderingDomains.IsQCAnalytic (F (some i)) (β i))
    (hVal:∀i j,∀z∈K i,∀w∈K j,F i z=F j w↔z=w)
    (hGerm:∀i j,∀z∈K i∩K j,F i=ᶠ[𝓝 z]F j)
    {R k:ℝ}(hk0:0≤k)(hk:k<1)(hB:∀i,(β i).normInf≤k)
    (hBound:∀i:ι,U (some i)⊆closedBall (0:ℂ) R)
    {T W:Set ℂ}(hT:IsOpen T)(hW:IsOpen W)(hWT:W⊆T)(hUT:U none⊆T)
    (hA:DifferentiableOn ℂ (F none) T)(hAI:InjOn (F none) T)
    (hWdis:∀i:ι,Disjoint (U (some i)) W)
    (hImgdis:∀i:ι,Disjoint (F (some i) '' U (some i)) (F none '' W))
    (hCon:IsConnected (⋃i,K i))(hMiss:IsCompact Wᶜ)
    (hHull:Wᶜ⊆filledHull (⋃i,K i))
    (hFar:∀R:ℝ,∃S,∀z:ℂ,S<‖z‖→R<‖F none z‖):
    ∃G:ℂ→ℂ,∃βG:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic G βG∧
      (∀i,∀z∈K i,G=ᶠ[𝓝 z] F i)∧EqOn G (F none) (filledHull (⋃i,K i))ᶜ:=by
  classical
  obtain ⟨V,hV,H,hH,hHI,hHF,hHGerm⟩:=actual_finite_compact_germ_glue K U F hK hU hKU hCont hInj hVal hGerm
  let B:=F none
  let C:=⋃i,K i
  let V₁(i:ι):Set ℂ:=V (some i)
  let W₁:=V none∪W
  let O:= (⋃i,V₁ i)∪W₁
  let J(z:ℂ):ℂ:=if z∈W then B z else H z
  have hVo(i:ι):IsOpen (V₁ i):=(hV (some i)).1
  have hW₁:IsOpen W₁:=(hV none).1.union hW
  have hJV(i:ι):EqOn J (F (some i)) (V₁ i):=by
    intro z hz
    have hNot:z∉W:=fun hw=>disjoint_left.1 (hWdis i) ((hV _).2.2 hz) hw
    simp [J,hNot,hHF _ hz]
  have hJB:EqOn J B W₁:=by
    intro z hz
    by_cases he:z∈W
    · simp [J,he]
    · have hzV:z∈V none:=hz.resolve_right he
      simp [J,he,B,hHF _ hzV]
  change EqOn J (F none) W₁ at hJB
  have hWT':W₁⊆T:=union_subset ((hV none).2.2.trans hUT) hWT
  have hJd:DifferentiableOn ℂ J W₁:=(hA.mono hWT').congr hJB
  have hJI:InjOn J O:=by
    intro z hz w hw he
    rcases hz with hz|hz
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      rcases hw with hw|hw
      · obtain ⟨j,hj⟩:=mem_iUnion.1 hw
        apply hHI (mem_iUnion.2 ⟨some i,hi⟩) (mem_iUnion.2 ⟨some j,hj⟩)
        rw [hHF _ hi,hHF _ hj,←hJV i hi,←hJV j hj]
        exact he
      · rcases hw with hw|hw
        · apply hHI (mem_iUnion.2 ⟨some i,hi⟩) (mem_iUnion.2 ⟨none,hw⟩)
          rw [hHF _ hi,hHF _ hw,←hJV i hi,←hJB (Or.inl hw)]
          exact he
        · have h1:F (some i) z∈F (some i) '' U (some i):=mem_image_of_mem _ ((hV _).2.2 hi)
          have h2:B w∈B '' W:=mem_image_of_mem _ hw
          rw [hJV i hi,hJB (Or.inr hw)] at he
          exact False.elim (disjoint_left.1 (hImgdis i) h1 (he.symm ▸ h2))
    · rcases hw with hw|hw
      · obtain ⟨i,hi⟩:=mem_iUnion.1 hw
        rcases hz with hz|hz
        · apply hHI (mem_iUnion.2 ⟨none,hz⟩) (mem_iUnion.2 ⟨some i,hi⟩)
          rw [hHF _ hz,hHF _ hi,←hJB (Or.inl hz),←hJV i hi]
          exact he
        · have h1:F (some i) w∈F (some i) '' U (some i):=mem_image_of_mem _ ((hV _).2.2 hi)
          have h2:B z∈B '' W:=mem_image_of_mem _ hz
          rw [hJB (Or.inr hz),hJV i hi] at he
          exact False.elim (disjoint_left.1 (hImgdis i) h1 (he ▸ h2))
      · rw [hJB hz,hJB hw] at he
        exact hAI (hWT' hz) (hWT' hw) he
  have hC:IsCompact C:=isCompact_iUnion hK
  have hCO:C⊆O:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    cases i with
    | none=>exact Or.inr (Or.inl ((hV none).2.1 hi))
    | some j=>exact Or.inl (mem_iUnion.2 ⟨j,(hV (some j)).2.1 hi⟩)
  have hO:IsOpen O:=(isOpen_iUnion hVo).union hW₁
  have hMiss':IsCompact Oᶜ:=hMiss.of_isClosed_subset hO.isClosed_compl (fun z hz hw=>hz (Or.inr (Or.inr hw)))
  have hHull':Oᶜ⊆filledHull C:=fun z hz=>hHull (fun hw=>hz (Or.inr (Or.inr hw)))
  have hJfar:∀R:ℝ,∃S,∀z:ℂ,S<‖z‖→R<‖J z‖:=by
    intro R
    obtain ⟨s,hs⟩:=hFar R
    obtain ⟨t,ht⟩:=hMiss.isBounded.subset_closedBall (0:ℂ)
    refine ⟨max s t,?_⟩
    intro z hz
    have hzW:z∈W:=by by_contra he;exact ((le_max_right _ _).trans_lt hz).not_ge (mem_closedBall_zero_iff.1 (ht he))
    rw [hJB (Or.inr hzW)]
    exact hs z ((le_max_left _ _).trans_lt hz)
  obtain ⟨G,bG,hG,hGC,hGE⟩:=actual_global_QC_of_local_network_germs V₁ (fun i=>F (some i)) β
    hVo hQC hJV hk0 hk hB (iUnion_subset fun i=>(hV (some i)).2.2.trans (hBound i))
    hW₁ hJd hJI hC hCon hCO hMiss' hHull' hJfar
  refine ⟨G,bG,hG,?_,?_⟩
  · intro i z hz
    have he:=hGC z (mem_iUnion.2 ⟨i,hz⟩)
    cases i with
    | none=>
      have hz':z∈V none:=(hV none).2.1 hz
      exact he.trans (Filter.eventually_of_mem (hW₁.mem_nhds (Or.inl hz')) hJB)
    | some j=>
      have hz':z∈V₁ j:=(hV (some j)).2.1 hz
      exact he.trans (Filter.eventually_of_mem ((hVo j).mem_nhds hz') (hJV j))
  · intro z hz
    have hzW:z∈W:=by by_contra he;exact hz (hHull he)
    exact (hGE hz).trans (hJB (Or.inr hzW))

end GeneralMultibrot.ActualAKLSFiniteNetworkSeed
