/- All actual phase paths of one raw angular channel, with a single
forced degree-bounded parent deck change. Instantiated from three
consecutive genuine states and existing normalized parent marks. -/
module
public import GeneralMultibrot.ActualValueBandConcreteHost
public import GeneralMultibrot.ActualPhaseASelectedRawChannel
public import GeneralMultibrot.ActualValueRawCyclePaths
public import GeneralMultibrot.ActualRawPhaseSheetChain
public import GeneralMultibrot.ActualRawBandForwardPhysical
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualMarkedLittleReturn
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 7500000

theorem actual_PhaseA_child_iterate_maps {d p q r:ℕ}(hq:2≤q)(hr:0<r){c:ℂ}
    (L:LittleReturn d c ((p*q)*r))(i:Fin p)(j:Fin q)(n:ℕ):
    MapsTo ((criticalIter d c)^[p*n])
      (actualFlower L (childPhase i j)) (actualFlower L (childPhase i ((childSuccessor hq)^[n] j))) :=by
  rw[iterate_mul]
  induction n with
  | zero=>simp only[iterate_zero,id_eq];exact mapsTo_id _
  | succ n ih=>
    rw[iterate_succ_apply',iterate_succ']
    exact (actual_phase_child_successor hq hr L i _).comp ih

theorem actual_PhaseA_value_raw_cycle {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))
    (Lnext:LittleReturn d c ((p*q)*r))
    (O:ReturnGeom Lold)(G:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)
    (St:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lmid⊆littleFill Lold)
    {y₂:ℂ}(hyN:ExactPeriodicPoint d c y₂ (p*q))
    (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))∪
        range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y₂)))
    (hSubNext:littleFill Lnext⊆littleFill Lmid)
    {ϑ:ℝ}(hϑ:ϑ∈landingAngles d hd c Nnext.y)
    (B:FilledEnd (flowerComplement Lmid 1) (actualFlower Lmid ⟨0,hy.1⟩))
    {b:ℂ}(D₀:DiskCoordinates B.D b){p' P θ:ℂ→ℂ}{h:ℝ}
    (hp':Univ (physicalDomain (ball (0:ℂ) 1)
      (fun j:Fin q=>D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j)))) p')
    (hpa:p' 0=D₀.ψ (B.H N.y))
    (E:UniversalEnd (physicalDomain (ball (0:ℂ) 1)
      (fun j:Fin q=>D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))))
      (𝓝ˢ (D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) (⟨0,by omega⟩:Fin q))))) θ P h)
    (M:BasedPetalMark (physicalDomain (ball (0:ℂ) 1)
      (fun j:Fin q=>D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))))
      (D₀.ψ '' (B.H '' (criticalIter d c '' littleFill Lmid)))
      (D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) (⟨0,by omega⟩:Fin q)))) p' P h)
    {I:ℂ→ℂ}(hId:DifferentiableOn ℂ I (ball 0 1))(hIm:MapsTo I (ball 0 1) (ball 0 1))(hI0:I 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,(criticalIter d c)^[p] (B.Q (D₀.φ (p' (I z))))=B.Q (D₀.φ (p' z))):
    let f:=criticalIter d c
    let F:=f^[p]
    let i₀:Fin p:=⟨0,hy.1⟩
    let j₀:Fin q:=⟨0,by omega⟩
    let Ω:=cell d hd c X 1 (St.sample i₀)
    let K:=actualFlower Lmid i₀
    let Q:=fun j:Fin q=>f^[j.val*p+i₀.val+1] '' littleFill Lmid
    let T:=fun j:Fin q=>actualFlower Lnext (childPhase i₀ j)
    let Z:=fun j:Fin q=>D₀.ψ '' (B.H '' T j)
    let Qn:=fun j:Fin q=>D₀.ψ '' (B.H '' Q j)
    let Y:=physicalDomain (ball (0:ℂ) 1) Z
    let R:=B.Q∘D₀.φ∘p'
      ∃α U V:ℝ,∃k:ℤ,α∈landingAngles d hd c Nnext.y∧phaseAngle α=phaseAngle ϑ∧
        (d:ℝ)^(p*q)*U=N.A+k∧(d:ℝ)^(p*q)*V=N.B+k∧
        N.A≤U∧U<α∧α<V∧V≤N.B∧
      let D:ℝ:=(d:ℝ)^(p*q)
      let C:=Icc N.A N.B×ˢIoo (0:ℝ) 1
      let β:=D*α-k
      let w:=fun z:ℝ×ℝ=>physicalStrip hd c (z.2/D,(z.1+k)/D)
      β∈Ioo N.A N.B∧β∈landingAngles d hd c Nnext.y∧
      ∃g:ℂ→ℂ,DifferentiableOn ℂ g Ω∧InjOn g Ω∧g N.y=p' 0∧
        (∀j,g ''Q j=Qn j)∧(∀j,g ''T j=Z j)∧
      ∃m:ℤ,-(d:ℤ)≤m∧m≤0∧∃zret zraw:ℝ×ℝ→ℂ,
      ContinuousOn zret C∧MapsTo zret C (ball 0 1)∧
        (∀z∈C,R (zret z)=physicalStrip hd c (z.2,z.1))∧
        (∀z∈C,p' (zret z)=g (physicalStrip hd c (z.2,z.1)))∧
        Tendsto (fun t:ℝ=>zret (N.A,t)) (𝓝[>]0) (𝓝 0)∧
      ContinuousOn zraw C∧MapsTo zraw C (ball 0 1)∧
        (∀z∈C,zraw z=M.L.T' (M.L.T (zret z)+m))∧
        (∀z∈C,R (zraw z)=physicalStrip hd c (z.2,z.1))∧
        (∀z∈C,R ((Nat.iterate I q) (zraw z))=w z)∧
      (∀z∈C,(Nat.iterate I q) (zraw z)=zret ((z.1+k)/D,z.2/D))∧
      Tendsto (fun t:ℝ=>(M.L.T (zraw (β,t))).im) (𝓝[>]0) (𝓝 0)∧
      (∀j≤q,∀z∈C,p' ((Nat.iterate I (q-j)) (zraw z))=g ((F^[j]) (w z)))∧
      (∀j:Fin q,Tendsto (fun t:ℝ=>p' ((Nat.iterate I (q-j.val)) (zraw (β,t)))) (𝓝[>]0)
        (𝓝 (g ((F^[j.val]) Nnext.y))))∧
      (∀j:Fin q,g ((F^[j.val]) Nnext.y)∈Z j):=by
  intro f F i₀ j₀ Ω K Q T Z Qn Y R
  have hpq:0<p*q:=Nat.mul_pos hy.1 (by omega)
  obtain ⟨hAper,_⟩:=actual_next_state_anchor hd hq hy Lold Lmid St N
  obtain ⟨hVper,hVfill⟩:=actual_next_state_anchor hd hr hyN Lmid Lnext N Nnext
  have hVQ:Nnext.y∈f '' littleFill Lmid:=image_mono hSubNext hVfill
  have hvFix:f^[p*q] Nnext.y=Nnext.y:=hVper.periodic.2
  have hVNe:Nnext.y≠N.y:=by
    intro he
    have hlt:p<p*q:=by simpa only[Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hy.1
    exact hlt.ne (hAper.2.symm.trans (he ▸ hVper.2))
  obtain ⟨α,U,V,k,hα,hαϑ,hU,hV,hAU,hαU,hαV,hVB,hRaw,u,v,hu,hv,huFix,hvFix',huL,hvL⟩:=
    actual_PhaseA_selected_raw_channel hd hq hc hy Lold Lmid G St N hVQ hvFix hVNe hϑ
  refine ⟨α,U,V,k,hα,hαϑ,hU,hV,hAU,hαU,hαV,hVB,?_⟩
  dsimp only
  obtain ⟨g,hgd,hgi,hgm,hge,hGK,hga,hQeq,hTeq,W,hWo,hWs,hWb,hQW,hBand,hWΩ,hDis,hgb,hY⟩:=
    actual_PhaseA_value_band_concrete_host hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext B D₀ hpa
  have E':UniversalEnd Y (𝓝ˢ (g ''T j₀)) θ P h:=by rw[hTeq j₀];exact E
  have hQ0:Q j₀=f ''littleFill Lmid:=by simp[Q,j₀,i₀]
  have hQM:g '' (f ''littleFill Lmid)=D₀.ψ '' (B.H '' (f ''littleFill Lmid)):=by
    have H:=hQeq j₀
    change g ''Q j₀=D₀.ψ '' (B.H ''Q j₀) at H
    rw[hQ0] at H
    exact H
  obtain ⟨M',hM'⟩:=actual_based_petal_mark_same_line_transport (Y:=Y) hQM.symm (hTeq j₀).symm M
  obtain ⟨hKΩ,hQ,hT,hTD⟩:=actual_PhaseA_value_physical_petals hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext
  have hvT:Nnext.y∈T j₀:=by
    have H:=(actual_state_next_flowers hd hr hc hyN (show (0:ℝ)<1 by norm_num) Lmid Lnext G Gnext N Nnext hSubNext (childPhase i₀ j₀)).2.2.1
    simpa[T,childPhase,i₀,j₀] using H
  have hQG:f ''littleFill Lmid⊆filledJuliaSet d c:=by
    rintro z ⟨t,ht,rfl⟩
    have H:t∈filledJuliaSet d c:=littleCycle_subset_filled hpq Lmid (mem_littleCycle.2 ⟨0,hpq,t,ht,by simp⟩)
    change f t∈filledJuliaSet d c
    rwa[←preimage_filledJuliaSet hd c] at H
  have hQ0G:Q j₀⊆filledJuliaSet d c:=hQ0.symm ▸ hQG
  have hYX:Y⊆ball (0:ℂ) 1:=sdiff_subset
  have hpC:GeneralMultibrot.CanonicalHyperbolic.Univ Y p':=⟨hp'.diff,hp'.maps,hp'.deriv_ne,hp'.lift⟩
  obtain ⟨hRd,hRreg⟩:=actual_filled_projection_regular B D₀ hpC hYX
  have hIter:=actual_physical_inverse_iterate (F:=F) (R:=R) hId hIm hI0 hBack q
  have hBackFull:∀z∈ball (0:ℂ) 1,f^[p*q] (R ((Nat.iterate I q) z))=R z:=by
    intro z hz
    rw[iterate_mul];exact hIter.2.2.2 _ hz
  have hGe:∀z∈W,(B.Q∘D₀.φ) (g z)=z:=fun z hz=>hge _ (hWΩ hz)
  obtain ⟨hβ,hβL,m,hm,hm0,zret,zraw,hRetc,hRetm,hRetPhys,hRetNorm,hRetLim,hRawc,hRawm,hDeck,
    hRawPhys,hFull,hExact,hU0,hULim,hSel⟩:=actual_value_raw_cycle_paths hd hpq hc Lmid G N
      hWo hWs hWb (hQ0 ▸ (hQ j₀).2.1) (hQ0 ▸ (hQ j₀).2.2.1)
      (hQ0 ▸ (hQ j₀).2.2.2.1) (hQ0 ▸ (hQ j₀).2.2.2.2.1) hQG (hQ0 ▸ hQW)
      (hT j₀).2.1 (hT j₀).2.2.1 (hT j₀).2.2.2.1 (hT j₀).2.2.2.2
      (hQ0 ▸ (hT j₀).1) (hQ0 ▸ (hQ j₀).2.2.2.2.2) hBand
      (hgd.mono hWΩ) (hgi.mono hWΩ) hgb hY hGe hp' E' hga M'
      hIter.1 hIter.2.1 hIter.2.2.1 hRd hRreg hBackFull hU hV hAU hVB hαU hαV hu huL hvT hα hvFix
  have hpqD:0<(d:ℝ)^(p*q):=by positivity
  let C:=Icc N.A N.B×ˢIoo (0:ℝ) 1
  let D:ℝ:=(d:ℝ)^(p*q)
  let β:=D*α-k
  let w:=fun z:ℝ×ℝ=>physicalStrip hd c (z.2/D,(z.1+k)/D)
  have hC:IsPreconnected C:=isPreconnected_Icc.prod isPreconnected_Ioo
  have hwc:ContinuousOn w C:=(continuousOn_physicalStrip hd hc.1).comp
    (show Continuous (fun z:ℝ×ℝ=>(z.2/D,(z.1+k)/D)) by fun_prop).continuousOn
      (fun z hz=>div_pos hz.2.1 hpqD)
  have hFwd:=actual_raw_band_forward_physical hd hc.1 hU hV
  have hWant:∀j≤q,MapsTo ((F^[j])∘w) C Ω:=by
    intro j hj z hz
    by_cases h:j=q
    · subst j
      have H:=hFwd.2 hz
      exact hWΩ (hBand (by simpa only[show F^[q]=f^[p*q] from (iterate_mul _ _ _).symm] using H))
    · let j':Fin q:=⟨j,lt_of_le_of_ne hj h⟩
      obtain ⟨Wj,hWjo,hWjs,hWjb,hQj,hBandj,hWjΩ,hDj⟩:=
        actual_PhaseA_all_raw_phase_band_reservoirs hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext
          hU hV hVQ hα ⟨hαU.le,hαV.le⟩ j'
      have H:=hFwd.1 (p*j) hz
      exact hWjΩ (hBandj (by simpa only[j',show F^[j]=f^[p*j] from (iterate_mul _ _ _).symm] using H))
  have hReturn:f^[p*q] ''littleFill Lmid=littleFill Lmid:=actual_return_image_little_fill hd Lmid G.Ueq G.Vconn G.Vbounded G.zero
  have hUQ:u∈Q j₀:=hQ0.symm ▸ hu
  have ha_j:∀j≤q,(F^[j]) u∈K:=by
    intro j hj
    by_cases h:j=q
    · subst j
      rw[show F^[q]=f^[p*q] from (iterate_mul _ _ _).symm,huFix]
      exact (hQ j₀).1 (hQ j₀).2.2.2.2.2.1
    · let j':Fin q:=⟨j,lt_of_le_of_ne hj h⟩
      have hStart:((childSuccessor hq)^[j]) j₀=j':=by
        apply Fin.ext;rw[childSuccessor_iterate_val];change (0+j)%q=j
        rw[zero_add,Nat.mod_eq_of_lt j'.isLt]
      have H:f^[p*j] u∈Q ((childSuccessor hq)^[j] j₀):=actual_phase_A_petal_iterate_maps hq Lmid hReturn i₀ j₀ j hUQ
      rw[hStart] at H
      rw[show F^[j]=f^[p*j] from (iterate_mul _ _ _).symm]
      exact (hQ j').1 H
  have hKglob:K⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨j,t,ht,rfl⟩:=mem_iUnion.1 hz
    obtain ⟨v,hv,he⟩:=littleCycle_residue hpq Lmid ht (j.val*p+i₀.val+1)
    exact littleCycle_subset_filled hpq Lmid (mem_littleCycle.2 ⟨_,Nat.mod_lt _ hpq,v,hv,he⟩)
  have hYK:flowerComplement Lmid 1⊆Kᶜ:=fun z hz hK=>hz.2 (mem_iUnion.2 ⟨i₀,hK⟩)
  let γ:ℝ→ℝ×ℝ:=fun t=>(N.A,t)
  have hγ:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈C:=(show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono
    fun t ht=>⟨left_mem_Icc.2 N.gap.2.2.1.le,ht⟩
  have hD:0<D:=hpqD
  have hUeq:(N.A+k)/D=U:=by
    apply (div_eq_iff hD.ne').2
    calc
      N.A+k=D*U:=hU.symm
      _=U*D:=mul_comm _ _
  have hwL:Tendsto (w∘γ) (𝓝[>]0) (𝓝 u):=by
    have H:Tendsto (fun t=>physicalStrip hd c (t,U)) (𝓝[>]0) (𝓝 u):=by
      simp only[physicalStrip_eq_angle_ray];exact huL
    change Tendsto (fun t:ℝ=>physicalStrip hd c (t/D,(N.A+k)/D)) (𝓝[>]0) (𝓝 u)
    rw[hUeq]
    exact H.comp (actual_tendsto_positive_rescale hD)
  have hM'eq:M'.L=M.L:=hM'
  rw[hM'eq] at hDeck hU0 hULim hSel
  have hChain:=actual_raw_phase_sheet_chain B hYK D₀ hpC hYX (St.jordan i₀).isOpen hKΩ hgd hgm hge hGK
    (F:=F) (G:=I) (return_continuous d c p) hId hIm hI0 hBack hC hRawc hRawm hwc hFull hγ hU0 hULim hwL
  have hProj:∀j≤q,∀z∈C,p' ((Nat.iterate I (q-j)) (zraw z))=g ((F^[j]) (w z)):=fun j hj=>
    (hChain j hj (hWant j hj) (ha_j j hj)).1
  have hαeq:(β+k)/D=α:=by
    apply (div_eq_iff hD.ne').2
    change D*α-(k:ℝ)+k=α*D
    ring
  have hwβ:Tendsto (fun t:ℝ=>w (β,t)) (𝓝[>]0) (𝓝 Nnext.y):=by
    have H:Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>]0) (𝓝 Nnext.y):=by
      simp only[physicalStrip_eq_angle_ray];exact hα
    change Tendsto (fun t:ℝ=>physicalStrip hd c (t/D,(β+k)/D)) (𝓝[>]0) (𝓝 Nnext.y)
    rw[hαeq]
    exact H.comp (actual_tendsto_positive_rescale hD)
  have hChildAnchor(j:Fin q):(F^[j.val]) Nnext.y∈T j:=by
    have hStart:((childSuccessor hq)^[j.val]) j₀=j:=by
      apply Fin.ext;rw[childSuccessor_iterate_val];change (0+j.val)%q=j.val
      rw[zero_add,Nat.mod_eq_of_lt j.isLt]
    have H:=actual_PhaseA_child_iterate_maps hq (by omega:0<r) Lnext i₀ j₀ j.val hvT
    rw[hStart] at H
    simpa only[show F^[j.val]=f^[p*j.val] from (iterate_mul _ _ _).symm] using H
  have hβMem:∀ᶠ t:ℝ in 𝓝[>]0,(β,t)∈C:=(show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono
    fun t ht=>⟨⟨hβ.1.le,hβ.2.le⟩,ht⟩
  have hSelLim(j:Fin q):Tendsto (fun t:ℝ=>p' ((Nat.iterate I (q-j.val)) (zraw (β,t)))) (𝓝[>]0)
      (𝓝 (g ((F^[j.val]) Nnext.y))) :=by
    have hVK:(F^[j.val]) Nnext.y∈K:=(hQ j).1 ((hT j).1 (hChildAnchor j))
    have hGl:=((hgd.differentiableAt ((St.jordan i₀).isOpen.mem_nhds (hKΩ hVK))).continuousAt.tendsto.comp
      (((return_continuous d c p).iterate j.val).continuousAt.tendsto.comp hwβ))
    exact hGl.congr' (hβMem.mono fun t ht=>(hProj j.val j.isLt.le (β,t) ht).symm)
  have hSelZ(j:Fin q):g ((F^[j.val]) Nnext.y)∈Z j:=by
    have e:g ''T j=Z j:=hTeq j
    rw[←e]
    exact mem_image_of_mem _ (hChildAnchor j)
  exact ⟨hβ,hβL,g,hgd,hgi,hga,hQeq,hTeq,m,hm,hm0,zret,zraw,hRetc,hRetm,hRetPhys,hRetNorm,hRetLim,
    hRawc,hRawm,hDeck,hRawPhys,hFull,hExact,hSel,hProj,hSelLim,hSelZ⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
