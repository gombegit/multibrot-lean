/- A physical named record from an arbitrary actual last satellite
attachment in an arbitrary fixed-base satellite tail. All chart branches, central marks,
and both sides of the reciprocal strip are retained. -/
module
public import GeneralMultibrot.UnboundedPhysicalParentWitness
public import GeneralMultibrot.UnboundedSiblingTailPhysicalWitness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (Sat Disks sJ diskRad)
open ParamRays (Full Par Wk Lem2 coord)
open ActualSibling19 UnboundedSiblingChildChart UnboundedActualNamedBuilderUpper
open UnboundedActualDelayChain UnboundedActualTailDelay UnboundedCenterIntegerIndex
open ActualSatelliteContactMarkMatching CenterContactDynamics
open ActualParameterBoettcher ActualDynamicalBoettcher ParameterRaysCore
open ActualDynamicalRayOrder ActualRayReturnOrder ActualParamRayExterior
open ActualLogRayDepth
open SatelliteChains (UU)
variable [Deg:CuspDegree]
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false

structure NamedTailParentRecord (ε K C₂ B RT ρ l M t:ℝ)(Q₀ Q p k pBase:ℕ)(a c cBase:ℂ)(Φ:ℂ→ℂ) where
  cPar:ℂ
  hcPar:cPar∈attractingPeriodLocus Deg.d p
  parComponent:connectedComponentIn (hyperbolicLocus Deg.d) cPar=connectedComponentIn (hyperbolicLocus Deg.d) a
  APar:HyperbolicMultiplierChart Deg.d p cPar
  FPar:ℂ→ℂ
  hFPar:ContinuousOn FPar (closedBall 0 1)
  hEqPar:EqOn FPar APar.ψ (ball 0 1)
  ζ:ℂ
  hζ:‖ζ‖=1
  hPrim:IsPrimitiveRoot (ζ^(Deg.d-1)) k
  A:HyperbolicMultiplierChart Deg.d (p*k) c
  hA0:A.ψ 0=c
  F:ℂ→ℂ
  hF:ContinuousOn F (closedBall 0 1)
  hEq:EqOn F A.ψ (ball 0 1)
  hFInj:InjOn F (closedBall 0 1)
  hAttach:F 1=FPar ζ
  hRoot:F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)
  hImg:F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus Deg.d) c)
  hRel:∀η∈closedBall (0:ℂ) 1,∃ z,PeriodicPointOfPeriod Deg.d (F η) z (p*k)∧cycleMultiplier Deg.d (F η) z (p*k)=η^(Deg.d-1)
  b:ℂ
  hPeriod:ExactPeriodicPoint Deg.d (F 1) b p
  hMultiplier:cycleMultiplier Deg.d (F 1) b p=ζ^(Deg.d-1)
  hc:IsCenter Deg.d c (p*k)
  hTail:Tail Deg.d Q pBase cBase (p*k) c
  hNon:pBase<p*k
  X:Full K (Real.log ε)
  hXn:X.n=p*k
  hXk:X.k=k
  hXU:X.U=UU Q
  hX1:X.Y.ψ 1=F 1
  hX0:X.Y.ψ 0=c
  hRad:∀J:ℝ,0<J→(sJ J).re<Real.log ε→X.Y.ψ (Real.exp (-1/J))=A.ψ (diskRad J)
  hLem2:Lem2 X ‖deriv A.ψ 0‖ C₂ B RT
  hUpper:∀v:ℂ,RT<‖v‖→B<v.im→coord X.Y.ψ v∈connectedComponentIn (hyperbolicLocus Deg.d) a
  hLower:∀v:ℂ,RT<‖v‖→v.im<0→coord X.Y.ψ v∈connectedComponentIn (hyperbolicLocus Deg.d) c
  P:ℂ→ℂ
  hP:EqOn X.Y.ψ P (ball 1 ε)
  hPana:AnalyticOnNhd ℂ P (ball 1 ρ)
  hP1:P 1=F 1
  hDer:∀ μ : ℂ,‖μ-1‖≤ρ/8 → l*‖deriv A.ψ 0‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤M*‖deriv A.ψ 0‖
  hLip:∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
    l/2*‖deriv A.ψ 0‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖deriv A.ψ 0‖*‖x-y‖
  hPInj:InjOn P (closedBall (1:ℂ) t)
  hWake:∃ α β:ℝ,Par X Φ α β∧Wk X Φ α β c
  D:Disks X.sat
  hW:∀i:ℤ,D.W i 0=orbitPoint Deg.d c 0 (idx X.n i)
  hLand:∀i:ℤ,X.θ i∈landingAngles Deg.d Deg.hd c (D.B i 0)
  hWitness:PhysicalTailWitness pBase cBase Q₀ X.sat D

/-- True last-link record. The component basepoint is not changed by an
unidentified multiplier root: the child's ζ=1 is normalized at the
actual link's attachment. -/
theorem actual_named_tail_parent_record {ε K C₁ C₂ B RT ρ l M t:ℝ}
    (E:ExteriorData Deg.d)(hE:∀x,E.chart x=parameterPhi Deg.d Deg.hd x)
    {Φ:ℂ→ℂ}(hNamed:NamedBuilderUpper Deg.hd Φ ε K C₁ C₂ B RT ρ l M t)
    {Q₀ Q p k:ℕ}(hQ₀:Q₀≤Q)(hQ:2≤Q)(hkQ:k≤Q)
    {pBase:ℕ}{cBase a c:ℂ}(hCh:Tail Deg.d Q pBase cBase p a)(lk:Link Deg.d p k a c):
    Nonempty (NamedTailParentRecord ε K C₂ B RT ρ l M t Q₀ Q p k pBase a c cBase Φ):=by
  obtain ⟨a₀,b₀,ha₀,hb₀,Ap,Ac,Fp,Fc,η,b,hAc,hBc,hFp,hEp,hFc,hEc,hη,hPrim,hAttach,hRoot,hb,hbM⟩:=lk.mark
  have hPrimB:IsPrimitiveRoot (cycleMultiplier Deg.d (Fc 1) b p) k:=hbM.symm ▸ hPrim
  obtain ⟨A,F,hA0,hF,hEq,hFInj,hF1,hImg,hRel⟩:=actual_child_root_chart Deg.hd lk.hk lk.hb hRoot hb hPrimB
  have hAttach':F 1=Fp η:=hF1.trans hAttach
  have hRoot':F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c):=hF1.symm ▸ hRoot
  have hbRoot:ExactPeriodicPoint Deg.d (F 1) b p:=hF1.symm ▸ hb
  have hbM':cycleMultiplier Deg.d (F 1) b p=η^(Deg.d-1):=hF1.symm ▸ hbM
  have hPrimB':IsPrimitiveRoot (cycleMultiplier Deg.d (F 1) b p) k:=hbM'.symm ▸ hPrim
  have hParComponent:connectedComponentIn (hyperbolicLocus Deg.d) a₀=connectedComponentIn (hyperbolicLocus Deg.d) a:=by
    have hMem:=hAc ▸ Ap.center_mem
    exact connectedComponentIn_eq hMem
  have hU:1≤UU Q:=by unfold UU;nlinarith [sq_nonneg (Real.log (2*(Q:ℝ)))]
  obtain ⟨X,hXn,hXk,hXU,hX1,hX0,hXcont,hXsub,hRad,_,_,hLem2,hUpper,hLower,
    ⟨P,hP,hPana,hP1,hDer,hLip,hPInj⟩,⟨α,β,hPar,hWake,hShort⟩,
    D,Fm,j,hj,hFmk,hFmp,hFmS,hFmC,hFmW,hCov,hDW,hDB,hLand,hR,G,T,hT,hGF,hTau⟩:=
    hNamed p k lk.hk a₀ c ha₀ lk.hb Ap A Fp F hFp hEp hF hEq hFInj hRoot' η hη hPrim hAttach' (UU Q) hU
  have hCon:(phaseContacts Deg.d c (p*k) 0).Nonempty:=⟨Fm.P 0 0,by simpa [UnboundedActualCycLabels.idx] using hFmC 0⟩
  obtain ⟨b',hb',hp',_⟩:=actual_satellite_center_physical_parent_match Deg.hd lk.hk E hE lk.hb hCon hRoot'
    (show ExactPeriodicPoint Deg.d (F 1) b p from hbRoot) hPrimB'
  have hContact:∃ p':ℕ,∃ b':ℂ,X.n=X.k*p'∧b'∈phaseContacts Deg.d c X.n 1∧ExactPeriodicPoint Deg.d c b' p':=
    ⟨p,b',by rw [hXn,hXk,mul_comm],hXn.symm ▸ hb',hp'⟩
  have hBAll:∀i:ℤ,∃ j':ℕ,j'<X.n∧D.B i 0∈phaseContacts Deg.d c X.n j':=by
    intro i
    refine ⟨idx (p*k) (i+j),?_,hXn.symm ▸ hDB i⟩
    rw [hXn];exact idx_lt lk.hb.1 _
  let A':HyperbolicMultiplierChart Deg.d X.n c:=hXn.symm ▸ A
  have hA'eq:A'.ψ=A.ψ:=cast_multiplier_chart_psi hXn.symm A
  have hA'0:A'.ψ 0=c:=by rw [hA'eq];exact hA0
  have hRad':∀J:ℝ,0<J→(sJ J).re<Real.log ε→X.Y.ψ (Real.exp (-1/J))=A'.ψ (diskRad J):=by rw [hA'eq];exact hRad
  have hR':∀i t ζ,X.R.diskPt i t ζ=logRay Deg.d Deg.hd (A'.ψ ζ) (ParamRays.dp (X.θ i) t):=by rw [hA'eq];exact hR
  have hW':∀i:ℤ,D.W i 0=orbitPoint Deg.d c 0 (idx X.n i):=by rw [hXn];exact hDW
  have hTail:Tail Deg.d Q pBase cBase (p*k) c:=Tail.sat hCh lk hkQ
  have hNon:pBase<p*k:=hCh.period_ge.trans_lt (by
    calc p=p*1:=by simp
         _<p*k:=Nat.mul_lt_mul_of_pos_left (by have:=lk.hk;omega) lk.ha.1)
  have hXTail:Tail Deg.d Q pBase cBase X.n c:=hXn.symm ▸ hTail
  have hXNon:pBase<X.n:=by rwa [hXn]
  have hWitness:=physical_tail_witness_from_full X D hQ₀ hQ hXU hXNon hXTail hW' hContact A' hA'0 hRad' hR' hLand hBAll
  have hHigh:∀v:ℂ,RT<‖v‖→B<v.im→coord X.Y.ψ v∈connectedComponentIn (hyperbolicLocus Deg.d) a:=by rw [←hParComponent];exact hUpper
  exact ⟨⟨a₀,ha₀,hParComponent,Ap,Fp,hFp,hEp,η,hη,hPrim,A,hA0,F,hF,hEq,hFInj,hAttach',hRoot',hImg,hRel,
    b,hbRoot,hbM',lk.hb,hTail,hNon,X,hXn,hXk,hXU,hX1,hX0,hRad,hLem2,hHigh,hLower,P,hP,hPana,hP1,hDer,hLip,hPInj,
    ⟨α,β,hPar,hWake⟩,D,hW',hLand,hWitness⟩⟩

end GeneralMultibrot.ActualSibling21
