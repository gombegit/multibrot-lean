/- Genuine uniform hard-range families, from arbitrary bounded-record
satellite chains. Every parent and positive sibling is assembled in
the same actual Entry class; no auxiliary metric or ray-profile law. -/
module
public import GeneralMultibrot.UnboundedPhysicalParentWitness
public import GeneralMultibrot.UnboundedRecordSiblingCutoff
public import GeneralMultibrot.UnboundedPhysicalParentBoundaryMatch
public import GeneralMultibrot.UnboundedSiblingActualItem
public import GeneralMultibrot.UnboundedSiblingActualHardProfiles
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (Sat Disks sJ diskRad)
open ParamRays (Full Par Wk Lem2 coord)
open ActualSibling19 UnboundedActualNamedBuilderUpper
open UnboundedActualDelayChain UnboundedCenterIntegerIndex
open ActualParameterBoettcher ActualDynamicalBoettcher ParameterRaysCore
open ActualDynamicalRayOrder ActualRayReturnOrder ActualParamRayExterior
open ActualParameterShiftedModel ActualParamRayProfileBridge
open UnboundedHardCopyAssembly UnboundedSiblingAnglesGeneral
open SatelliteChains (UU)
variable [Deg:CuspDegree]
set_option maxHeartbeats 4200000
set_option linter.unusedSectionVars false

lemma lem2_restrict_far {C Λ:ℝ}{X:Full C Λ}{s C₂ B RT RT':ℝ}(h:RT≤RT')
    (L:Lem2 X s C₂ B RT):Lem2 X s C₂ B RT':=
  ⟨L.pos,L.lower,L.upper,fun T hT hIm=>L.up T (h.trans_lt hT) hIm⟩

structure HardRecordProfile (E:ExteriorData Deg.d)(Φ:ℂ→ℂ)
    (ε K C₂ B RTnamed ρ l M t RT Cg K₀:ℝ)(Q₀ Q p k q J₀:ℕ)(a c:ℂ) where
  R:NamedParentRecord ε K C₂ B RTnamed ρ l M t Q₀ Q p k a c Φ
  α:ℝ
  β:ℝ
  γ:ℝ
  wakePoint:ℂ
  hPar:Par R.X Φ α β
  hWake:Wk R.X Φ α β wakePoint
  hAngle:α≤γ
  hland₀:Tendsto (fun s=>parameterStrip E (s,α)) (𝓝[>]0) (𝓝 (R.X.Y.ψ 1))
  hland₁:Tendsto (fun s=>parameterStrip E (s,β)) (𝓝[>]0) (𝓝 (R.X.Y.ψ 1))
  hlandS:Tendsto (fun s=>parameterStrip E (s,γ)) (𝓝[>]0) (𝓝 (coord R.X.Y.ψ (q:ℂ)))
  hq100:(100:ℝ)≤q
  hJ:J₀≤q/2
  hRTq:RT≤(q:ℝ)/2
  hU0:0≤K₀*R.X.U
  hUq:K₀*R.X.U≤(q:ℝ)/100
  hCq:Real.logb (Deg.d:ℝ) Cg≤(q:ℝ)/100
  profile:RayProfiles R.X.n q J₀ E R.X.Y.ψ RT (K₀*R.X.U) B Cg α β γ

/-- Actual hard-record parameter profiles, uniformly in the record, last
relative period, old absolute period and every earlier rotation. -/
theorem actual_uniform_hard_record_family (E:ExteriorData Deg.d)
    (hE:∀x,E.chart x=parameterPhi Deg.d Deg.hd x)
    {Φ:ℂ→ℂ}(hExt:ExtMap Deg.hd Φ){θ:ℝ}(hθ:0<θ)(hθ1:θ<1):
    ∃ ε K C₂ B RTnamed ρ l M t RT Cg K₀ b:ℝ,∃ Q₀ Qmin J₀:ℕ,
      0<ε∧ε<1/2∧0<K∧1≤C₂∧0<B∧0<RTnamed∧0<ρ∧0<l∧0<M∧ε<t∧t≤ρ/8∧
      RTnamed<RT∧2*Real.pi/RT≤min (ε/4) (1/2)∧1≤Cg∧1≤K₀∧0<b∧
      (∀ (X:Full K (Real.log ε)) {A F:ℂ→ℂ},AnalyticOnNhd ℂ A (ball 0 1)→
        ContinuousOn F (closedBall 0 1)→EqOn F A (ball 0 1)→
        (∀J:ℝ,0<J→(sJ J).re<Real.log ε→X.Y.ψ (Real.exp (-1/J))=A (diskRad J))→
        ∀ τ:ℝ,|τ|<b→F (phaseAngle (τ/((Deg.d-1:ℕ):ℝ)))=X.Y.ψ (phaseAngle τ)) ∧
      ∀ Q p k:ℕ,Qmin≤Q→k≤Q→
        let q:=⌊(Q:ℝ)^(θ/2)⌋₊
        q^2≤k→∀ a c:ℂ,Chain Deg.d Q p a→Link Deg.d p k a c→
          Nonempty (HardRecordProfile E Φ ε K C₂ B RTnamed ρ l M t RT Cg K₀ Q₀ Q p k q J₀ a c):=by
  obtain ⟨ε,K,C₁,C₂,B,RTnamed,ρ,l,M,t,hε,hε1,hK,hC₁,hC₂,hB,hRTnamed,hρ,hl,hM,hεt,htρ,hNamed⟩:=
    actual_uniform_named_builder_upper Deg.hd E hE hExt
  obtain ⟨Q₀,hEntry⟩:=actual_entry_from_chain_NF (C:=K) (Λ:=Real.log ε) E hE hK
  let 𝓒 : Set (Sat K (Real.log ε)):=physicalClass Q₀
  let D:=physicalClassDisks (C:=K) (Λ:=Real.log ε) Q₀
  obtain ⟨hI,hRay,hEclass,hSeed⟩:=hEntry (physical_class_ray (C:=K) (Λ:=Real.log ε) Q₀)
  let RT₀:=1+max RTnamed (2*Real.pi/min (ε/4) (1/2))
  have hRT₀:0<RT₀:=by dsimp [RT₀];linarith [le_max_left RTnamed (2*Real.pi/min (ε/4) (1/2))]
  have hRTle:RTnamed<RT₀:=by dsimp [RT₀];linarith [le_max_left RTnamed (2*Real.pi/min (ε/4) (1/2))]
  obtain ⟨RT,C₁₇,C₈,C₁',B₂,hRT,hRT₀le,h17,h8,h1',hB₂,N₁,hItem⟩:=actual_item_uniform E hE hK D hEclass hExt hC₂ hB hRT₀
  have hSmall':2*Real.pi/RT≤min (ε/4) (1/2):=by
    have hmin:0<min (ε/4) (1/2):=lt_min (by positivity) (by norm_num)
    have hL:2*Real.pi/min (ε/4) (1/2)≤RT:=by
      have h:=le_max_right RTnamed (2*Real.pi/min (ε/4) (1/2))
      exact (show 2*Real.pi/min (ε/4) (1/2)≤RT₀ by dsimp [RT₀];linarith).trans hRT₀le
    rw [div_le_iff₀ hmin] at hL
    rw [div_le_iff₀ hRT]
    nlinarith
  have hSmall:2*Real.pi/RT≤min (Real.exp (Real.log ε)/4) (1/2):=by rwa [Real.exp_log hε]
  obtain ⟨p₀,k₀,N₂,J₀,Cg,K₀,K₂,hCg,hK₀,hK₂,hProf⟩:=actual_complete_hard_profiles E hE hK
    hSeed hI hEclass hExt (θ:=θ) (C₂₄:=B₂) (B₀:=B₂) hθ hθ1 hRT hB hC₂ (by linarith:0≤C₁₇) h8 h1' hSmall
  obtain ⟨b,hb,hBoundary⟩:=actual_uniform_real_root_match (C:=K) (Real.log ε)
  obtain ⟨N₃,hBoundaryQ⟩:=actual_uniform_positive_root_match (C:=K) (Real.log ε)
  let N:=max N₁ (max N₂ (max k₀ N₃))
  let Cnum:=max C₁₇ K₂
  obtain ⟨Qcut,hQcut⟩:=actual_record_sibling_cutoff hθ hθ1 N Cnum (by dsimp [Cnum];linarith [le_max_left C₁₇ K₂])
  let Qmin:=max Q₀ (max p₀ Qcut)
  refine ⟨ε,K,C₂,B,RTnamed,ρ,l,M,t,RT,Cg,K₀,b,Q₀,Qmin,J₀,hε,hε1,hK,hC₂,hB,hRTnamed,hρ,hl,hM,hεt,htρ,
    hRTle.trans_le hRT₀le,hSmall',hCg,hK₀,hb,hBoundary,?_⟩
  intro Q p k hQmin hkQ q hkq a c hChain lk
  have hQ₀:Q₀≤Q:=(le_max_left _ _).trans hQmin
  have hp₀:p₀≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans hQmin)
  have hCut:Qcut≤Q:=(le_max_right _ _).trans ((le_max_right _ _).trans hQmin)
  obtain ⟨hQ,hqN,hqQ,hqL⟩:=hQcut Q hCut
  have hq2:2≤q:=(le_max_left _ _).trans hqN
  have hNq:N≤q:=(le_max_right _ _).trans hqN
  have hN1:N₁≤q:=(le_max_left _ _).trans hNq
  have hN2:N₂≤q:=(le_max_left _ _).trans ((le_max_right _ _).trans hNq)
  have hk0:k₀≤q:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNq))
  have hN3:N₃≤q:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNq))
  have hqk:q≤k:=by nlinarith
  have hU:0≤UU Q:=by unfold UU;positivity
  have hStart:C₁₇*UU Q≤q:=(mul_le_mul_of_nonneg_right (le_max_left _ _) hU).trans hqL
  have hLarge:K₂*UU Q≤q:=(mul_le_mul_of_nonneg_right (le_max_right _ _) hU).trans hqL
  obtain ⟨R⟩:=actual_named_parent_record E hE hNamed hQ₀ hQ hkQ hChain lk
  let X:=R.X
  have hX:X.sat∈𝓒:=physical_witness_membership R.hWitness
  let DC:=D X.sat hX
  obtain ⟨hWmark,hBmark⟩:=chosen_physical_center_marks hX R.D
  have hn2:2≤X.n:=by rw [R.hXn];have:=lk.ha.1;have:=lk.hk;nlinarith
  have hW1:DC.W 1 0=c:=by
    rw [hWmark,R.hW,idx_one hn2]
    simp [orbitPoint,criticalIter,show Deg.d≠0 by have:=Deg.hd;omega]
  have hLand:∀i:ℤ,X.θ i∈landingAngles Deg.d Deg.hd c (DC.B i 0):=by intro i;rw [hBmark];exact R.hLand i
  let A':HyperbolicMultiplierChart Deg.d X.n c:=R.hXn.symm ▸ R.A
  have hA'eq:A'.ψ=R.A.ψ:=cast_multiplier_chart_psi R.hXn.symm R.A
  have hA'0:A'.ψ 0=c:=by rw [hA'eq];exact R.hA0
  have hRad':∀J:ℝ,0<J→(sJ J).re<Real.log ε→X.Y.ψ (Real.exp (-1/J))=A'.ψ (diskRad J):=by rw [hA'eq];exact R.hRad
  have hRel':∀η∈closedBall (0:ℂ) 1,∃ z,PeriodicPointOfPeriod Deg.d (R.F η) z X.n∧cycleMultiplier Deg.d (R.F η) z X.n=η^(Deg.d-1):=by rw [R.hXn];exact R.hRel
  have hEq':EqOn R.F A'.ψ (ball 0 1):=by rw [hA'eq];exact R.hEq
  have hRoot:X.Y.ψ 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c):=R.hX1.symm ▸ R.hRoot
  have hBper:ExactPeriodicPoint Deg.d (X.Y.ψ 1) R.b p:=R.hX1.symm ▸ R.hPeriod
  have hBPrim:IsPrimitiveRoot (cycleMultiplier Deg.d (X.Y.ψ 1) R.b p) k:=R.hX1.symm ▸ (R.hMultiplier.symm ▸ R.hPrim)
  have hInj:InjOn X.Y.ψ (ball 1 (Real.exp (Real.log ε))):=by
    rw [Real.exp_log hε]
    intro x hx y hy he
    apply R.hPInj (mem_closedBall.2 ((mem_ball.1 hx).le.trans hεt.le)) (mem_closedBall.2 ((mem_ball.1 hy).le.trans hεt.le))
    rw [←R.hP hx,←R.hP hy];exact he
  obtain ⟨α₀,β₀,hPar₀,hWk₀⟩:=R.hWake
  obtain ⟨W,hWp,hWq,c',hc',hr,hLA,hLB,hInside⟩:=actual_sibling_record X DC lk.hk R.hXn R.hXk hq2
    (by rw [R.hXk];exact hkq) R.hXU E hE hExt lk.hb R.hX0 hW1 hRoot hBper hBPrim hInj hWk₀
    A' hA'0 hRad' hLand R.hF hEq' R.hFInj R.hX1.symm R.hImg hRel'
  have hWqQ:W.q≤Q:=hWq.symm ▸ hqQ
  have hXhc:IsCenter Deg.d c X.n:=R.hXn.symm ▸ lk.hb
  have hXCh:Chain Deg.d Q X.n c:=R.hXn.symm ▸ R.hChain
  obtain ⟨hζEq,hζ,hPrim,bS,hbS,hbSM,AS,FS,hAS0,hFS,hEqS,hInjS,hFS1,hImgS,hRelS,hLink,hChS,
    Y,hYn,hYk,hYU,hY1,hY0,hYrad,hYpar,hYwk,hYlem,DS,hYwitness⟩:=
    actual_positive_sibling_physical_witness hε hεt E hE hExt hNamed.toBase W hQ₀ hQ hWp hWqQ hXhc hXCh A' hA'0 R.hF hEq' hRel' c' (by simpa [hWq] using hc') (by simpa [hWq] using hr) (by simpa [hWq] using hLA) (by simpa [hWq] using hLB) (by simpa [hWq] using hInside)
  have hY:Y.sat∈𝓒:=physical_witness_membership hYwitness
  let AS':HyperbolicMultiplierChart Deg.d (p*k*W.q) c':=congrArg (fun n:ℕ=>n*W.q) R.hXn ▸ AS
  have hAS'eq:AS'.ψ=AS.ψ:=cast_multiplier_chart_psi (congrArg (fun n:ℕ=>n*W.q) R.hXn) AS
  have hYrad':∀J:ℝ,0<J→(sJ J).re<Real.log ε→Y.Y.ψ (Real.exp (-1/J))=AS'.ψ (diskRad J):=by rw [hAS'eq];exact hYrad
  have hEqS':EqOn FS AS'.ψ (ball 0 1):=by rw [hAS'eq];exact hEqS
  have hcL:=actual_center_mem_locus Deg.hd lk.hb
  have hcL':c'∈attractingPeriodLocus Deg.d (p*k*W.q):=by rw [←R.hXn,hWq];exact actual_center_mem_locus Deg.hd hc'
  have hLem2:=lem2_restrict_far hRTle.le R.hLem2
  have hqDef:W.q=⌊(W.p:ℝ)^(θ/2)⌋₊:=by rw [hWp,hWq]
  obtain ⟨i,hiX,hiW⟩:=hItem X Y hX hY W (by rw [R.hXk];exact hN1.trans hqk) (by rw [hWq];exact hN1)
    (by rw [hWp,hWq];exact hStart) hYn hYk hYU θ hqDef p k lk.hk R.hXn R.hXk c c' hcL hcL' R.A AS' R.F FS
    R.hF R.hEq hFS hEqS' R.hX1.symm R.hRad hYrad' hLem2 R.b hBper hBPrim _ hζEq hζ hPrim hFS1 c' hYpar hYwk
  have hiP:i.W.p=Q:=(congrArg SibP.Rec.p hiW).trans hWp
  have hiQ:i.W.q=q:=(congrArg SibP.Rec.q hiW).trans hWq
  have hiA:i.W.A=W.A:=congrArg SibP.Rec.A hiW
  have hiB:i.W.B=W.B:=congrArg SibP.Rec.B hiW
  have hγ:i.W.ga i.W.q=W.ga W.q:=congrArg (fun R:SibP.Rec=>gam Deg.d R.n R.A R.B R.q R.q) hiW
  have hα:i.W.th0=W.th0:=congrArg (fun R:SibP.Rec=>theta Deg.d R.n R.A) hiW
  have hiLem:Lem2 i.X ‖deriv R.A.ψ 0‖ C₂ B RT:=hiX.symm ▸ lem2_restrict_far (hRTle.le.trans hRT₀le) R.hLem2
  obtain ⟨β,aW,hPar,hWake,hq100,hJ₀,hRTq,hU0,hUq,hCq,hProfiles⟩:=hProf i (by rw [hiP];exact hp₀)
    (by rw [hiX,R.hXk];exact hk0.trans hqk) (by rw [hiQ];exact hN2) (by rw [hiQ,hiX,R.hXU];exact hLarge) _ hiLem
  rw [hα,hiX] at hPar hWake
  rw [hiQ] at hq100 hJ₀ hRTq hUq hCq
  rw [hiX] at hU0 hUq
  rw [hα,hγ,hiQ,hiX] at hProfiles
  have hAngle:W.th0≤W.ga W.q:=by
    obtain ⟨hlo,_,_⟩:=gam_bounds Deg.hd X.Y.n_pos W.AB W.width W.q2 (j:=W.q) (by have:=W.q2;omega) le_rfl
    exact sub_nonneg.1 hlo.le
  have hland0:Tendsto (fun s=>parameterStrip E (s,W.th0)) (𝓝[>]0) (𝓝 (X.Y.ψ 1)):=by
    exact hPar.land₀.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs;exact actual_param_rayG_eq_strip hExt E hE hs)
  have hland1:Tendsto (fun s=>parameterStrip E (s,β)) (𝓝[>]0) (𝓝 (X.Y.ψ 1)):=by
    exact hPar.land₁.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs;exact actual_param_rayG_eq_strip hExt E hE hs)
  have hRootQ':R.F (phaseAngle (1/((W.q:ℝ)*((Deg.d-1:ℕ):ℝ))))=coord X.Y.ψ (W.q:ℂ):=
    hBoundaryQ X R.A.ψ_analytic R.hF R.hEq R.hRad W.q (by rw [hWq];exact hN3) W.q2
  have hYland:Y.Y.ψ 1=coord X.Y.ψ (q:ℂ):=by rw [hY1,hFS1,hRootQ',hWq]
  have hlandS:Tendsto (fun s=>parameterStrip E (s,W.ga W.q)) (𝓝[>]0) (𝓝 (coord X.Y.ψ (q:ℂ))):=by
    rw [←hYland]
    exact hYpar.land₀.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs;exact actual_param_rayG_eq_strip hExt E hE hs)
  exact ⟨⟨R,W.th0,β,W.ga W.q,aW,hPar,hWake,hAngle,hland0,hland1,hlandS,hq100,hJ₀,hRTq,hU0,hUq,hCq,hProfiles⟩⟩

end GeneralMultibrot.ActualSibling21
