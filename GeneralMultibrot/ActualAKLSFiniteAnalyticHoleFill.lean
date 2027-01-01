/- Actual finite analytic continuation across the missing
physical disks, with exact open collar matches and an injective
proper global map. The completed map retains every chart/ray
germ on the original compact network. -/
module
public import GeneralMultibrot.ActualAKLSAnalyticHoleTargets
public import GeneralMultibrot.ActualAKLSLocalQCGlobal

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open TauCeti GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSFinitePhaseComparisons
open GeneralMultibrot.ActualAKLSContactContourNesting GeneralMultibrot.ActualAKLSAnalyticAnnularContour
open GeneralMultibrot.ActualAKLSPhysicalHoleCharts GeneralMultibrot.ActualAKLSAnalyticHoleTargets
namespace GeneralMultibrot.ActualAKLSFiniteAnalyticHoleFill
set_option maxHeartbeats 6000000

theorem actual_finite_analytic_hole_fill {m:ℕ}{C O:Set ℂ}
    (hO:IsOpen O)(hCO:C⊆O)
    (P:Fin m→HoleChart C O)
    (hDis:Pairwise (fun i j=>Disjoint (P i).V (P j).V))
    (hCover:Oᶜ⊆⋃i,disk (P i).A)
    (hOuter:∀i w,w∈annularBand (P i).h→1<‖w‖→(P i).A w∈(⋃j,closedDisk (P j).A)ᶜ)
    {J:ℂ→ℂ}(hJ:DifferentiableOn ℂ J O)(hJi:InjOn J O)
    (hFar:∀R:ℝ,∃S:ℝ,∀z:ℂ,S<‖z‖→R<‖J z‖):
    ∃F:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic F β∧
      EqOn F J (⋃i,closedDisk (P i).A)ᶜ∧
      (∀z∈C,F=ᶠ[𝓝 z]J)∧
      (∀R:ℝ,∃S:ℝ,∀z:ℂ,S<‖z‖→R<‖F z‖):=by
  classical
  let A(i:Fin m):ℂ≃ₜℂ:=(P i).A
  let D(i:Fin m):Set ℂ:=disk (A i)
  let L(i:Fin m):Set ℂ:=closedDisk (A i)
  let X:=(⋃i,L i)ᶜ
  let Y:=(⋃i,D i)ᶜ
  have hL(i:Fin m):IsCompact (L i):=(isCompact_closedBall _ _).image (A i).continuous
  have hBig:IsCompact (⋃i,L i):=isCompact_iUnion hL
  have hX:IsOpen X:=hBig.isClosed.isOpen_compl
  have hD(i:Fin m):IsOpen (D i):=(A i).isOpenMap _ isOpen_ball
  have hDL(i:Fin m):D i⊆L i:=image_mono ball_subset_closedBall
  have hDX:∀i,D i⊆(Xᶜ):=fun i z hz hzx=>hzx (mem_iUnion.2 ⟨i,hDL i hz⟩)
  have hDisL:Pairwise (fun i j=>Disjoint (L i) (L j)):=fun _ _ h=>(hDis h).mono (P _).hClosed (P _).hClosed
  have hY: Y⊆O:=by intro z hz;by_contra he;exact hz (hCover he)
  have hXY:X⊆Y:=fun z hz he=>hz (iUnion_mono hDL he)
  have hCX:C⊆X:=by
    intro z hz hL'
    obtain ⟨i,hi⟩:=mem_iUnion.1 hL'
    have hiV:z∈(P i).V:=(P i).hClosed hi
    obtain ⟨p,_,he⟩:=(P i).hV
    have hnot:z∈Cᶜ:=connectedComponentIn_subset _ _ (he ▸ hiV)
    exact hnot hz
  obtain ⟨B,hOut,hDisB⟩:=actual_analytic_hole_targets hO P hDisL hCover hOuter hJ hJi hFar
  let E(i:Fin m):Set ℂ:=disk (B i).B
  have hED(i:Fin m):E i⊆closedDisk (B i).B:=image_mono ball_subset_closedBall
  have hEdis:Pairwise (fun i j=>Disjoint (E i) (E j)):=fun _ _ h=>(hDisB h).mono (hED _) (hED _)
  let G(i:Fin m):ℂ→ℂ:=(B i).B∘(A i).symm
  have hGz(i:Fin m)(z:ℂ):G i z=(B i).B ((A i).symm z):=rfl
  have hGI(i:Fin m):InjOn (G i) (D i):=((B i).B.injective.comp (A i).symm.injective).injOn
  have hGImg(i:Fin m):G i '' D i=E i:=by
    change ((B i).B∘(A i).symm) '' ((A i) '' ball (0:ℂ) 1)=(B i).B '' ball (0:ℂ) 1
    rw [image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨w,⟨v,hv,rfl⟩,rfl⟩
      simpa using hv
    · intro hz
      exact ⟨(A i) z,mem_image_of_mem _ hz,(A i).symm_apply_apply z⟩
  have hGQC(i:Fin m):∃β,NoWanderingDomains.IsQCAnalytic (G i) β:=by
    obtain ⟨bI,hI⟩:=(P i).hA.inverse_isQCAnalytic
    have he:(A i).symm=((P i).hA.1.1.homeomorph (A i)).symm:=by
      ext z;apply (A i).injective;rw [(A i).apply_symm_apply]
      exact (((P i).hA.1.1.homeomorph (A i)).apply_symm_apply _).symm
    exact qc_comp (B i).hB (he.symm ▸ hI)
  choose βG hGQC' using hGQC
  let F(z:ℂ):ℂ:=if hz:∃i,z∈D i then G (Classical.choose hz) z else J z
  have hFD(i:Fin m):EqOn F (G i) (D i):=by
    intro z hz
    have he:∃j,z∈D j:=⟨i,hz⟩
    have he':Classical.choose he=i:=by
      by_contra hn
      exact disjoint_left.1 (hDisL hn) (hDL _ (Classical.choose_spec he)) (hDL _ hz)
    simp only [F,dif_pos he,he']
  have hFY:EqOn F J Y:=by
    intro z hz
    have he:¬∃i,z∈D i:=fun ⟨i,hi⟩=>hz (mem_iUnion.2 ⟨i,hi⟩)
    simp [F,he]
  let U(i:Fin m):Set ℂ:=D i∪((A i) '' annularBand (B i).h)
  have hU(i:Fin m):IsOpen (U i):=(hD i).union ((A i).isOpenMap _ (annularBand_open (B i).h))
  have hLU(i:Fin m):L i⊆U i:=by
    rintro _ ⟨w,hw,rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hw) with hn|hn
    · exact Or.inl (mem_image_of_mem _ (mem_ball_zero_iff.2 hn))
    · apply Or.inr;apply mem_image_of_mem
      change _<‖w‖∧‖w‖<_
      rw [hn]
      exact ⟨Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.2 (B i).hpos)),
        Real.one_lt_exp_iff.2 (mul_pos Real.two_pi_pos (B i).hpos)⟩
  have hBand(i:Fin m):annularBand (B i).h⊆annularBand (P i).h:=by
    intro w hw
    exact ⟨(Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (neg_le_neg (B i).hlt.le) Real.two_pi_pos.le)).trans_lt hw.1,
      hw.2.trans_le (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (B i).hlt.le Real.two_pi_pos.le))⟩
  have hFU(i:Fin m):EqOn F (G i) (U i):=by
    intro z hz
    rcases hz with hz|⟨w,hw,rfl⟩
    · exact hFD i hz
    · by_cases he:(A i) w∈D i
      · exact hFD i he
      · have hY':(A i) w∈Y:=by
          intro ha
          obtain ⟨j,hj⟩:=mem_iUnion.1 ha
          by_cases h:j=i
          · exact he (h ▸ hj)
          · exact disjoint_left.1 (hDis h) ((P j).hClosed (hDL j hj)) (((P i).hCollar (hBand i hw)).1)
        rw [hFY hY',hGz,(A i).symm_apply_apply,(B i).hEq _ hw]
  have hCoverAll:(X∪⋃i,U i)=univ:=by
    ext z
    simp only [mem_univ,iff_true]
    by_cases h:z∈X
    · exact Or.inl h
    · have he:z∈⋃i,L i:=by simpa [X] using h
      obtain ⟨i,hi⟩:=mem_iUnion.1 he
      exact Or.inr (mem_iUnion.2 ⟨i,hLU i hi⟩)
  have hFX:EqOn F J X:=hFY.mono hXY
  have hLocal(z:ℂ):∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 z]F:=by
    have hz:z∈X∪⋃i,U i:=by rw [hCoverAll];trivial
    rcases hz with hx|hx
    · obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (hX.mem_nhds hx)
      obtain ⟨g,β,hg,W,hW,hWz,hWU,hgJ⟩:=actual_globalize_compact_univalent
        isOpen_ball ((convex_ball z r).isSimplyConnected ⟨z,mem_ball_self hr⟩) isBounded_ball
        isCompact_singleton (singleton_nonempty z) (singleton_subset_iff.2 (mem_ball_self hr))
        (hJ.mono (hR.trans hXY |>.trans hY)) (hJi.mono (hR.trans hXY |>.trans hY))
      have hzW:z∈W:=hWz (mem_singleton z)
      refine ⟨g,β,hg,Filter.eventually_of_mem (hW.mem_nhds hzW) ?_⟩
      intro w hw
      exact (hgJ hw).trans (hFX (hR (hWU hw))).symm
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hx
      exact ⟨G i,βG i,hGQC' i,Filter.eventually_of_mem ((hU i).mem_nhds hi) (fun w hw=>(hFU i hw).symm)⟩
  have hFc:Continuous F:=by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨g,b,hg,hEq⟩:=hLocal z
    exact hg.1.1.continuous.continuousAt.congr_of_eventuallyEq hEq.symm
  have hFopen:IsOpenMap F:=by
    rw [isOpenMap_iff_nhds_le]
    intro z
    obtain ⟨g,b,hg,hEq⟩:=hLocal z
    have he:g z=F z:=hEq.self_of_nhds
    rw [←he,←Filter.map_congr hEq]
    exact isOpenMap_iff_nhds_le.1 hg.1.1.isOpenMap z
  have hYout(z:ℂ)(hz:z∈Y)(i:Fin m):J z∉E i:=by
    by_cases he:z∈X
    · exact fun hi=>hOut i (mem_image_of_mem J he) (hED i hi)
    · have hL':z∈⋃j,L j:=by simpa [X] using he
      obtain ⟨j,hj⟩:=mem_iUnion.1 hL'
      have hzj:z∉D j:=fun hh=>hz (mem_iUnion.2 ⟨j,hh⟩)
      have hΓ:z∈contour (A j):=by
        rw [←frontier_disk,frontier,(hD j).interior_eq,closure_disk]
        exact ⟨hj,hzj⟩
      have hImg:J z∈contour (B j).B:=by rw [(B j).hContour];exact mem_image_of_mem J hΓ
      by_cases h:j=i
      · subst j
        rintro hh
        obtain ⟨u,hu,he⟩:=hh
        obtain ⟨v,hv,hv'⟩:=hImg
        have huv:u=v:=(B i).B.injective (he.trans hv'.symm)
        exact (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hv).ge) (mem_ball_zero_iff.1 (huv ▸ hu))
      · exact fun hh=>disjoint_left.1 (hDisB h) (image_mono sphere_subset_closedBall hImg) (hED i hh)
  have hFinj:Injective F:=by
    intro z w he
    by_cases hz:∃i,z∈D i
    · obtain ⟨i,hi⟩:=hz
      by_cases hw:∃j,w∈D j
      · obtain ⟨j,hj⟩:=hw
        rw [hFD i hi,hFD j hj] at he
        by_cases hij:i=j
        · subst j;exact hGI i hi hj he
        · have h1:G i z∈E i:=hGImg i ▸ mem_image_of_mem _ hi
          have h2:G j w∈E j:=hGImg j ▸ mem_image_of_mem _ hj
          exact False.elim (disjoint_left.1 (hEdis hij) h1 (he.symm ▸ h2))
      · have hwy:w∈Y:=fun ha=>hw (mem_iUnion.1 ha)
        rw [hFD i hi,hFY hwy] at he
        have h1:G i z∈E i:=hGImg i ▸ mem_image_of_mem _ hi
        exact False.elim (hYout w hwy i (he ▸ h1))
    · have hzy:z∈Y:=fun ha=>hz (mem_iUnion.1 ha)
      by_cases hw:∃j,w∈D j
      · obtain ⟨j,hj⟩:=hw
        rw [hFY hzy,hFD j hj] at he
        have h1:G j w∈E j:=hGImg j ▸ mem_image_of_mem _ hj
        exact False.elim (hYout z hzy j (he.symm ▸ h1))
      · have hwy:w∈Y:=fun ha=>hw (mem_iUnion.1 ha)
        rw [hFY hzy,hFY hwy] at he
        exact hJi (hY hzy) (hY hwy) he
  have hFfar:∀R:ℝ,∃S:ℝ,∀z:ℂ,S<‖z‖→R<‖F z‖:=by
    intro R
    obtain ⟨s,hs⟩:=hFar R
    obtain ⟨t,ht⟩:=hBig.isBounded.subset_closedBall (0:ℂ)
    refine ⟨max s t,?_⟩
    intro z hz
    have hzx:z∈X:=fun he=>(lt_of_le_of_lt (le_max_right _ _) hz).not_ge (mem_closedBall_zero_iff.1 (ht he))
    rw [hFX hzx]
    exact hs z ((le_max_left _ _).trans_lt hz)
  have hT:Tendsto F (cocompact ℂ) (cocompact ℂ):=by
    rw [←Metric.cobounded_eq_cocompact,←tendsto_norm_atTop_iff_cobounded]
    apply Filter.tendsto_atTop.2
    intro R
    obtain ⟨S,hS⟩:=hFfar R
    filter_upwards [(tendsto_norm_cobounded_atTop (E:=ℂ)).eventually (eventually_gt_atTop S)] with z hz
    exact (hS z hz).le
  have hProper:IsProperMap F:=isProperMap_iff_tendsto_cocompact.2 ⟨hFc,hT⟩
  have hRangeOpen:IsOpen (range F):=by rw [←image_univ];exact hFopen _ isOpen_univ
  have hRangeClosed:IsClosed (range F):=by rw [←image_univ];exact hProper.isClosedMap _ isClosed_univ
  have hRange:range F=univ:=IsClopen.eq_univ ⟨hRangeClosed,hRangeOpen⟩ ⟨F 0,mem_range_self _⟩
  have hHomeo:IsHomeomorph F:=isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨hFc,hProper.isClosedMap,hFinj,range_eq_univ.1 hRange⟩
  let K:ℝ:=1+∑i,(βG i).K
  have hK:1≤K:=by dsimp [K];linarith [Finset.sum_nonneg (fun i (_:i∈Finset.univ)=>((βG i).one_le_K.trans' zero_le_one))]
  have hGK(i:Fin m):(βG i).K≤K:=by
    dsimp [K]
    linarith [Finset.single_le_sum (f:=fun i=>(βG i).K) (fun j _=>(βG j).one_le_K.trans' zero_le_one)
      (Finset.mem_univ i)]
  have hAE:∀ᵐ z:ℂ,DifferentiableAt ℝ F z∧dz F z≠0∧‖dzbar F z/dz F z‖≤(K-1)/(K+1):=by
    filter_upwards [ae_all_iff.2 (fun i=>local_qc_ae_ratio (hGQC' i) hK (hGK i))] with z hz
    have hzU:z∈X∪⋃i,U i:=by rw [hCoverAll];trivial
    rcases hzU with hzX|hzU
    · have hEq:F=ᶠ[𝓝 z]J:=Filter.eventually_of_mem (hX.mem_nhds hzX) hFX
      have hJD:DifferentiableAt ℂ J z:=hJ.differentiableAt (hO.mem_nhds (hY (hXY hzX)))
      have hFDiffer:DifferentiableAt ℂ F z:=hJD.congr_of_eventuallyEq hEq
      have hzbar:dzbar F z=0:=dzbar_eq_zero_of_differentiableAt_complex hFDiffer
      have hDer:deriv J z≠0:=TauCeti.deriv_ne_zero_of_injOn hJ hO hJi (hY (hXY hzX))
      have hDz:dz J z=deriv J z:=dz_eq_deriv_of_differentiableAt_complex hJD
      have hDzF:dz F z=dz J z:=by unfold dz;rw [hEq.fderiv_eq (𝕜:=ℝ)]
      refine ⟨hFDiffer.restrictScalars ℝ,hDzF.trans_ne (hDz.trans_ne hDer),?_⟩
      rw [hzbar,zero_div,norm_zero];exact div_nonneg (sub_nonneg.2 hK) (by linarith)
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hzU
      have hEq:F=ᶠ[𝓝 z]G i:=Filter.eventually_of_mem ((hU i).mem_nhds hi) (hFU i)
      have hd:=hEq.fderiv_eq (𝕜:=ℝ)
      have hdz:dz F z=dz (G i) z:=by unfold dz;rw [hd]
      have hdb:dzbar F z=dzbar (G i) z:=by unfold dzbar;rw [hd]
      exact ⟨(hz i).1.congr_of_eventuallyEq hEq,hdz.trans_ne (hz i).2.1,by rw [hdz,hdb];exact (hz i).2.2⟩
  obtain ⟨β,hQC,_⟩:=actual_qc_of_local_comparisons_ae_ratio hHomeo hK hAE hLocal
  exact ⟨F,β,hQC,hFX,fun z hz=>Filter.eventually_of_mem (hX.mem_nhds (hCX hz)) hFX,hFfar⟩

end GeneralMultibrot.ActualAKLSFiniteAnalyticHoleFill
