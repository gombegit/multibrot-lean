/- Positive sibling as a member of the same genuine bounded-record
physical class. The actual center, literal rays, chart and Chain Link
are retained, with no unidentified boundary branch. -/
module
public import GeneralMultibrot.UnboundedSiblingPhysicalWitness
public import GeneralMultibrot.UnboundedPhysicalTailClassSelector
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot
open UnboundedNearRoot.Cyc (Disks Sat sJ diskRad)
open ParamRays (Full Par Wk Lem2)
open ActualSibling19
open UnboundedSiblingChildChart UnboundedActualNamedBuilder
open UnboundedActualDelayChain UnboundedActualTailDelay UnboundedActualCenterFrame UnboundedCenterIntegerIndex
open ActualSatelliteContactMarkMatching CenterContactDynamics CenterPhaseDynamics
open ActualParameterBoettcher ActualDynamicalBoettcher ParameterRaysCore
open ActualDynamicalRayOrder ActualRayReturnOrder ActualParamRayExterior
open ActualParameterSectorSeparation ActualParameterShiftedModel
open SatelliteChains (UU)
variable [Deg:CuspDegree]
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false

/-- The positive sibling is in precisely the same fixed-record family. -/
theorem actual_positive_sibling_tail_physical_witness
    {ε K C₁ C₂ B RT ρ l M t:ℝ}(hε:0<ε)(hεt:ε<t)
    (E:ExteriorData Deg.d)(hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hExt:ExtMap Deg.hd Φ)
    (hNamed:NamedBuilder Deg.hd Φ ε K C₁ C₂ B RT ρ l M t)
    {X:Full K (Real.log ε)} {D:Disks X.sat}(W:Sb X D)
    {Q₀ Q:ℕ}(hQ₀:Q₀≤Q)(hQ:2≤Q)(hWQ:W.p=Q)(hqQ:W.q≤Q)
    {pBase:ℕ}{cBase c:ℂ}(hc:IsCenter Deg.d c X.n)(hTail:Tail Deg.d Q pBase cBase X.n c)
    (A:HyperbolicMultiplierChart Deg.d X.n c)(hA0:A.ψ 0=c)
    {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1))(hEq:EqOn F A.ψ (ball 0 1))
    (hRel:∀η∈closedBall (0:ℂ) 1,∃ z,PeriodicPointOfPeriod Deg.d (F η) z X.n∧cycleMultiplier Deg.d (F η) z X.n=η^(Deg.d-1))
    (c':ℂ)(hc':IsCenter Deg.d c' (X.n*W.q))
    (hr:F (phaseAngle (1/((W.q:ℝ)*((Deg.d-1:ℕ):ℝ))))∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c'))
    (hLA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle (W.ga W.q))) (𝓝[>]0)
      (𝓝 (F (phaseAngle (1/((W.q:ℝ)*((Deg.d-1:ℕ):ℝ)))))))
    (hLB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle (W.ga (W.q-1)))) (𝓝[>]0)
      (𝓝 (F (phaseAngle (1/((W.q:ℝ)*((Deg.d-1:ℕ):ℝ)))))))
    (hInside:c'∈connectedComponentIn
      (actualClosedParameterRay E (W.ga W.q) (F (phaseAngle (1/((W.q:ℝ)*((Deg.d-1:ℕ):ℝ)))))∪
       actualClosedParameterRay E (W.ga (W.q-1)) (F (phaseAngle (1/((W.q:ℝ)*((Deg.d-1:ℕ):ℝ))))))ᶜ
      (parameterStrip E (1,(W.ga W.q+W.ga (W.q-1))/2))):
    let ζ:=phaseAngle (1/((W.q:ℝ)*((Deg.d-1:ℕ):ℝ)))
    ζ=Complex.exp (2*(Real.pi:ℂ)*Complex.I/(((Deg.d-1:ℕ):ℂ)*(W.q:ℂ))) ∧
    ‖ζ‖=1∧IsPrimitiveRoot (ζ^(Deg.d-1)) W.q∧
    ∃ b,ExactPeriodicPoint Deg.d (F ζ) b X.n∧cycleMultiplier Deg.d (F ζ) b X.n=ζ^(Deg.d-1)∧
    ∃ (ASib:HyperbolicMultiplierChart Deg.d (X.n*W.q) c') (FSib:ℂ→ℂ),
      ASib.ψ 0=c'∧ContinuousOn FSib (closedBall 0 1)∧EqOn FSib ASib.ψ (ball 0 1)∧
      InjOn FSib (closedBall 0 1) ∧ FSib 1=F ζ∧
      FSib '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus Deg.d) c')∧
      (∀η∈closedBall (0:ℂ) 1,∃ z,PeriodicPointOfPeriod Deg.d (FSib η) z (X.n*W.q)∧cycleMultiplier Deg.d (FSib η) z (X.n*W.q)=η^(Deg.d-1))∧
      Link Deg.d X.n W.q c c' ∧ Tail Deg.d Q pBase cBase (X.n*W.q) c' ∧
    ∃ Y:Full K (Real.log ε),Y.n=X.n*W.q∧Y.k=W.q∧Y.U=UU W.p∧Y.Y.ψ 1=FSib 1∧Y.Y.ψ 0=c' ∧
      (∀ J:ℝ,0<J→(sJ J).re<Real.log ε→Y.Y.ψ (Real.exp (-1/J))=ASib.ψ (diskRad J)) ∧
      Par Y Φ (W.ga W.q) (W.ga (W.q-1))∧Wk Y Φ (W.ga W.q) (W.ga (W.q-1)) c' ∧
      Lem2 Y ‖deriv ASib.ψ 0‖ C₂ B RT ∧
      ∃ D':Disks Y.sat,PhysicalTailWitness pBase cBase Q₀ Y.sat D':=by
  intro ζ
  have hζEq:ζ=Complex.exp (2*(Real.pi:ℂ)*Complex.I/(((Deg.d-1:ℕ):ℂ)*(W.q:ℂ))):=by
    change phaseAngle (1/((W.q:ℝ)*((Deg.d-1:ℕ):ℝ)))=_
    unfold phaseAngle
    congr 1
    push_cast
    have hd1:((Deg.d-1:ℕ):ℂ)≠0:=by exact_mod_cast (show Deg.d-1≠0 by have:=Deg.hd;omega)
    have hqC:(W.q:ℂ)≠0:=by exact_mod_cast (show W.q≠0 by have:=W.q2;omega)
    field_simp <;> ring
  obtain ⟨hζ,hPrim,b,hb,hbM⟩:=positive_child_parent_mark Deg.hd W.q2 hc A hF hEq hRel
  have hPrimB:IsPrimitiveRoot (cycleMultiplier Deg.d (F ζ) b X.n) W.q:=hbM.symm ▸ hPrim
  obtain ⟨ASib,FSib,hASib0,hFSib,hEqSib,hInjSib,hSib1,hImgSib,hRelSib⟩:=actual_child_root_chart Deg.hd W.q2 hc' hr hb hPrimB
  have hcP:=actual_center_mem_locus Deg.hd hc
  have hcS:=actual_center_mem_locus Deg.hd hc'
  have hRoot:FSib 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c'):=hSib1.symm ▸ hr
  have hLink:Link Deg.d X.n W.q c c':=by
    refine ⟨hc,hc',W.q2, c,c',hcP,hcS,A,ASib,F,FSib,ζ,b,?_,?_,hF,hEq,hFSib,hEqSib,hζ,hPrim,hSib1,hRoot,?_,?_⟩
    · rw [←A.ψ_zero,hA0]
    · rw [←ASib.ψ_zero,hASib0]
    · exact hSib1.symm ▸ hb
    · exact hSib1.symm ▸ hbM
  have hCh:Tail Deg.d Q pBase cBase (X.n*W.q) c':=Tail.sat hTail hLink hqQ
  have hU:1≤UU W.p:=by unfold UU;nlinarith [sq_nonneg (Real.log (2*(W.p:ℝ)))]
  obtain ⟨Y,hYn,hYk,hYU,hY1,hY0,hYcont,hYsub,hRad,_,_,hLem2,_,
    ⟨P,hYP,hP,hP1,hDer,hLip,hPInj⟩,_,DSib,Fm,j,hj,hFmk,hFmp,hFmS,hFmC,hFmW,hCov,hDW,hDB,hLand,hR,G,T,hT,hGF,hTau⟩:=
    hNamed X.n W.q W.q2 c c' hcP hc' A ASib F FSib hF hEq hFSib hEqSib hInjSib hRoot ζ hζ hPrim hSib1 (UU W.p) hU
  have hYInj:InjOn Y.Y.ψ (ball 1 (Real.exp (Real.log ε))):=by
    rw [Real.exp_log hε]
    intro x hx y hy he
    apply hPInj (mem_closedBall.2 ((mem_ball.1 hx).le.trans hεt.le)) (mem_closedBall.2 ((mem_ball.1 hy).le.trans hεt.le))
    rw [←hYP hx,←hYP hy];exact he
  have hYroot:Y.Y.ψ 1∉Y.Y.ψ '' ball 0 1:=by
    intro he
    obtain ⟨z,hz,hzY⟩:=hYsub he
    have hz' : z∈closedBall (0:ℂ) 1:=ball_subset_closedBall hz
    have he':FSib z=FSib 1:=(hEqSib hz).trans (hzY.trans hY1)
    have h1:z=1:=hInjSib hz' (mem_closedBall_zero_iff.2 (by simp)) he'
    rw [h1] at hz
    norm_num [mem_ball_zero_iff] at hz
  have hYmb:Y.Y.ψ '' ball 0 1⊆multibrotSet Deg.d:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hYsub hz
    exact attracting_mem_multibrotSet Deg.hd (connectedComponentIn_subset _ _ (ASib.ψ_maps hw))
  have hMem:c'∈Y.Y.ψ '' ball 0 1:=⟨0,mem_ball_self one_pos,hY0⟩
  have hYrootEq:Y.Y.ψ 1=F ζ:=hY1.trans hSib1
  have hB':ExactPeriodicPoint Deg.d (Y.Y.ψ 1) b X.n:=hYrootEq.symm ▸ hb
  have hPr':IsPrimitiveRoot (cycleMultiplier Deg.d (Y.Y.ψ 1) b X.n) W.q:=hYrootEq.symm ▸ hPrimB
  obtain ⟨hPar,hWk⟩:=actual_literal_sibling_par_wake W Y E hE hExt hYn hB' hPr' hYInj
    (hYrootEq.symm ▸ hLA) (hYrootEq.symm ▸ hLB) hYcont hYmb hMem hYroot (hYrootEq.symm ▸ hInside)
  have hCon:(phaseContacts Deg.d c' (X.n*W.q) 0).Nonempty:=⟨Fm.P 0 0,by simpa [UnboundedActualCycLabels.idx] using hFmC 0⟩
  obtain ⟨b',hb',hpb',_⟩:=actual_satellite_center_physical_parent_match Deg.hd W.q2 E hE hc' hCon hr hb hPrimB
  have hContact:∃ p:ℕ,∃ b:ℂ,Y.n=Y.k*p∧b∈phaseContacts Deg.d c' Y.n 1∧ExactPeriodicPoint Deg.d c' b p:=
    ⟨X.n,b',by rw [hYn,hYk,mul_comm],hYn.symm ▸ hb',hpb'⟩
  have hBAll:∀i:ℤ,∃ j':ℕ,j'<Y.n∧DSib.B i 0∈phaseContacts Deg.d c' Y.n j':=by
    intro i
    refine ⟨idx (X.n*W.q) (i+j),?_,hYn.symm ▸ hDB i⟩
    rw [hYn];exact idx_lt hc'.1 _
  let AS':HyperbolicMultiplierChart Deg.d Y.n c':=hYn.symm ▸ ASib
  have hAS'eq:AS'.ψ=ASib.ψ:=cast_multiplier_chart_psi hYn.symm ASib
  have hAS'0:AS'.ψ 0=c':=by rw [hAS'eq];exact hASib0
  have hRad':∀J:ℝ,0<J→(sJ J).re<Real.log ε→Y.Y.ψ (Real.exp (-1/J))=AS'.ψ (diskRad J):=by rw [hAS'eq];exact hRad
  have hR':∀i t ζ,Y.R.diskPt i t ζ=ActualLogRayDepth.logRay Deg.d Deg.hd (AS'.ψ ζ) (ParamRays.dp (Y.θ i) t):=by rw [hAS'eq];exact hR
  have hW':∀i:ℤ,DSib.W i 0=orbitPoint Deg.d c' 0 (idx Y.n i):=by rw [hYn];exact hDW
  have hYTail:Tail Deg.d Q pBase cBase Y.n c':=hYn.symm ▸ hCh
  have hNlt:X.n<X.n*W.q:=by
    calc X.n=X.n*1:=by simp
         _<X.n*W.q:=Nat.mul_lt_mul_of_pos_left (by have:=W.q2;omega) hc.1
  have hYNon:pBase<Y.n:=by rw [hYn];exact hTail.period_ge.trans_lt hNlt
  have hYU':Y.U=UU Q:=by rw [hYU,hWQ]
  have hWitness:=physical_tail_witness_from_full Y DSib hQ₀ hQ hYU' hYNon hYTail hW' hContact AS' hAS'0 hRad' hR' hLand hBAll
  exact ⟨hζEq,hζ,hPrim,b,hb,hbM,ASib,FSib,hASib0,hFSib,hEqSib,hInjSib,hSib1,hImgSib,hRelSib,hLink,hCh,
    Y,hYn,hYk,hYU,hY1,hY0,hRad,hPar,hWk,hLem2,DSib,hWitness⟩

end GeneralMultibrot.ActualSibling21
