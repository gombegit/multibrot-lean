/- The actual measured canonical diagram of a near-class corrected
primitive cycle, with the true scale and outer bound. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPhaseWidthScale
public import GeneralMultibrot.ActualPrimitivePseudoCommonHoleSystem
public import GeneralMultibrot.ActualPrimitiveRoundOuterWidth
public import GeneralMultibrot.ActualPrimitiveCompleteArcsPositiveRows
public import GeneralMultibrot.ActualPrimitivePrimaryBandPreselection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric Bornology
open scoped Classical BigOperators
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitiveCompleteArcsPositiveRows GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitivePseudoPhaseWidthScale GeneralMultibrot.ActualPrimitivePseudoCommonHoleSystem
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveRoundOuterWidth
open GeneralMultibrot.ActualPrimitivePrimaryBandPreselection GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
namespace GeneralMultibrot.ActualPrimitivePseudoCompleteDiagramJointRows
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_pseudo_complete_measured_diagram_at_radius_QR_joint_rows {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p)
    {c:ℂ}(D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{bφ:BeltramiCoeff}{q:ℂ→ℂ}{C A:Set ℂ}
    (T:CycleData d p c φ A)(hφQC:IsQCAnalytic φ bφ)(hφ0:φ 0=0)
    (hC:IsCompact C)(hCE:C⊆D.E)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)
    (hOff:∀z∉C,φ z=z){ε:ℝ}(hε:0≤ε)(hε2:ε≤1/1000)(hSmall:∀z,‖fderiv ℝ q z‖≤ε)
    {κOut:ℝ}(hκOut:((1+ε)^2/(1-2*ε))^2≤κOut)(hκ105:κOut≤1.05):
    ∀(R:ℝ),2≤R→(∀i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A⊆closedBall 0 R)→C⊆closedBall 0 R→
    ((criticalIter d c∘φ)⁻¹'ball 0 (2*R)⊆ball 0 (2*R))→
    let F:=criticalIter d c∘φ
    let K:=fun i:Fin p=>F^[i.val] '' A
    let κ:ℝ:=(1+ε)^2/(1-2*ε)
      ∃L:PhysicalHoles (ball (0:ℂ) (2*R)) K,
      ∃(P:Option (Fin p)→ℂ→ℂ)(h:Option (Fin p)→ℝ)
      (H:Sys (physicalDomain (ball (0:ℂ) (2*R)) K) (physicalF (ball (0:ℂ) (2*R)) K) P h)
      (φ' θ:Fin p→ℂ→ℂ)(m:ℕ)(a:Fin m→Arc P h)(M:MeasuredCanonicalFamily H a)
      (A':Arcs p κOut ((1/h (some (phase 0)))/κ) (1/h none) 53)
      (b:A'.Arc→Arc P h)(idx:A'.Arc→Fin m)(forward:A'.Arc→Bool),
      EndExhaustion (U:=ball (0:ℂ) (2*R)) (K:=K) P h∧
      (∀i,ExteriorPair (K i) (φ' i) (θ i))∧
      (∀i,UniversalEnd (physicalDomain (ball (0:ℂ) (2*R)) K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))∧
      (1/h none≤(2*Real.pi)/Real.log 2)∧
      (∀i,((1/h (some (phase 0)))/κ)/(d:ℝ)≤A'.lw i)∧
      (∀α,b α=if forward α then a (idx α) else (a (idx α)).rev H.pos)∧
      (∀α,idx (A'.rev α)=idx α∧forward (A'.rev α)= !(forward α))∧
      (∀α,A'.X α=M.X (idx α)∧A'.X α=(b α).wid-2)∧
      (∀α,(b α).e=some (phase (A'.asrc α)))∧
      (∀α,(b α).f=some (phase (A'.atgt α)))∧
      (∀i,A'.lw i=1/h (some (phase i)))∧
      (∀u:Arc P h,u.e≠none→u.f≠none→2<u.wid→∃α,u.Eqv (b α)∧A'.X α=u.wid-2)∧
      (∀α β,α≠β→¬(b α).Eqv (b β))∧
      (∀α,0<M.X (idx α))∧
      (∀i j,i≠j→¬(a i).Rel H.pos (a j))∧
      (∀i,JointEnds (h (a i).e) (M.R i).lo (M.R i).hi (M.R i).W (M.R i).Φ)∧
      A'.horiz=∑j,if (a j).e=none∨(a j).f=none then 0 else M.X j:=by
  intro R hR hKR hCR hPre
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  let κ:ℝ:=(1+ε)^2/(1-2*ε)
  have hεlt:ε<1/2:=by linarith
  have hκ:1≤κ:=by dsimp[κ];rw[le_div_iff₀ (by linarith)];nlinarith
  have hκ0:0<κ:=zero_lt_one.trans_le hκ
  let O:=ball (0:ℂ) (2*R)
  have hR0:0<R:=by linarith
  have hOb:IsBounded O:=isBounded_ball
  have hOc:IsConnected O:=(convex_ball _ _).isConnected (nonempty_ball.2 (by positivity))
  have hOs:IsSimplyConnected O:=(convex_ball _ _).isSimplyConnected (nonempty_ball.2 (by positivity))
  have hOf:IsPreconnected Oᶜ:=bounded_simplyConnected_full isOpen_ball hOs hOb
  have hKO(i:Fin p):K i⊆O:=(hKR i).trans (closedBall_subset_ball (by linarith))
  have Lall:PhysicalHoles (univ:Set ℂ) K:=⟨hp,isOpen_univ,T.compact,fun _=>subset_univ _,fun i j h=>T.disjoint h⟩
  have hAllFull:IsPreconnected (⋃i,K i)ᶜ:=by
    have he:(⋃i,K i)ᶜ=physicalDomain univ K:=by ext z;simp[physicalDomain]
    rw[he]
    exact physical_domain_preconnected Lall (convex_univ.isSimplyConnected univ_nonempty) T.connected T.full T.nontriv
  obtain ⟨L,P,h,H,_,φ',θ,_,m,a,M,_,Ex,E,_,B,hCard,hNe,hAll,hInc,hErr⟩:=
    actual_pseudo_common_hole_system hd hp T hφ0 isOpen_ball hOb hOs hKO hPre
  have hSc:=actual_pseudo_all_phase_width_scale hd (by omega:0<p) D T hφQC hφ0 hC.isClosed hCE hq hφ hOff
    hε hεlt hSmall isOpen_ball hOb hOc hOf hKO hPre hAllFull E B
  have hOnto:∀t>0,∃Z∈outerF O,Z∩physicalDomain O K⊆P none ''S (min t (h none)):=by
    intro t ht
    obtain ⟨T,hTO,hTc,hTsub⟩:=Ex.outer (min t (h none)) (lt_min ht (H.pos none))
    exact ⟨Tᶜ,⟨T,hTO,hTc,subset_rfl⟩,fun z hz=>hTsub ⟨hz.2,hz.1⟩⟩
  have hOut:=actual_round_ambient_outer_height hR0 hKR (H.af none) hOnto
  have hWout:1/h none≤(2*Real.pi)/Real.log 2:=by
    have he:=one_div_le_one_div_of_le (show 0<Real.log 2/(2*Real.pi) by positivity) hOut
    simpa[one_div_div] using he
  let w:ℝ:=(1/h (some (phase 0)))/κ
  have hw:0<w:=div_pos (one_div_pos.2 (H.pos _)) hκ0
  have hUpper0(i:Fin p):1/h (some i)≤κ^2*w:=by
    have he:κ^2*w=κ*(1/h (some (phase 0))):=by dsimp[w];field_simp[hκ0.ne'] <;> ring
    rw[he];exact (hSc i).2
  have hκOut1:1≤κOut:=(one_le_pow₀ hκ).trans hκOut
  have hUpper(i:Fin p):1/h (some i)≤κOut*w:=(hUpper0 i).trans (mul_le_mul_of_nonneg_right hκOut hw.le)
  -- Choose the jointly controlled rectangles BEFORE selecting any
  -- measured arcs or fine contours. Width equality is pointwise, so
  -- all completeness and counting bounds remain the same.
  obtain ⟨M',hDX,hJoint⟩:=actual_joint_family_replacement H M hNe
  have hCard':Fintype.card {i:Fin m//0<M'.X i}+3≤3*p:=by
    have he:Fintype.card {i:Fin m//0<M'.X i}=Fintype.card {i:Fin m//0<M.X i}:=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i=>by rw[hDX])
    rwa[he]
  have hAll':∀u:Arc P h,2<u.wid→∃i,u.Rel H.pos (a i)∧0<M'.X i:=by
    intro u hu
    obtain ⟨i,hi,hpos⟩:=hAll u hu
    exact ⟨i,hi,by rwa[hDX]⟩
  have hInc':∀e,∑k,incid a k e*M'.X k≤1/h e:=by simp_rw[hDX];exact hInc
  have hErr':∑e,(1/h e-∑k,incid a k e*M'.X k)≤53*p:=by simp_rw[hDX];exact hErr
  obtain ⟨A',b,idx,forward,hRep,hRev,hW,hSrc,hTgt,hLw,hComp,hDiff,hPos,hMass⟩:=
    actual_complete_arcs_with_positive_distinct_rows H a M' hw hκOut1 hκ105 hUpper hCard' hNe hAll' hInc' hErr'
  refine ⟨L,P,h,H,φ',θ,m,a,M',A',b,idx,forward,Ex,E,B,hWout,?_,
    hRep,hRev,hW,hSrc,hTgt,hLw,hComp,hDiff,hPos,hNe,hJoint,hMass⟩
  intro i
  rw[hLw i]
  have hE:w/(d:ℝ)=(1/h (some (phase 0)))/(κ*(d:ℝ)):=by dsimp[w];ring
  rw[hE];exact (hSc (phase i)).1

end GeneralMultibrot.ActualPrimitivePseudoCompleteDiagramJointRows
