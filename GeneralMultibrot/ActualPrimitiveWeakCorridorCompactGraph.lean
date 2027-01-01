/- Actual compact same-center eligible graph over the complete
boundary-to-center model corridor. The frame inputs of the limit
lemma are supplied by genuine original linked returns, not assumed.
Weak source containment supplies the common physical trap, and
the closed OO-to-Weak theorem supplies the literal limiting source.
This is the compact graph needed for finite multiplicity transport;
it does not assert a scalar projector zero-set or its multiplicity. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakCorridorEligibleGraphLimit
public import GeneralMultibrot.ActualPrimitiveOriginalLinkedCorridorFrameProvider
public import Mathlib.Topology.Sequences
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveWeakCorridorEligibleGraphLimit
open GeneralMultibrot.ActualPrimitiveOriginalLinkedCorridorFrameProvider
open GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.FramedUnicriticalGerm
namespace GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
set_option maxHeartbeats 5000000

def ActualEligibleGraph {d n:ℕ}{g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(a:ℂ)(Y:Set ℂ):Set (ℂ × ℂ):=
  let A:=coeffScale d n σ
  {q|q.2∈Y∧q.1∈closure (X.openClass d (n+1) A L Up a)∧
    ∃W:Weak d (n+1) A (X.nr d (n+1) A) X.R L Up X.Q X.H (closure X.W) a q.1,
    ∃R:MarkedReturnData d (n+1) q.1,R.L.U=W.source.E∧R.L.V=W.source.V∧q.1∈multibrotSet d∧
      (∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d q.1)^[i] ''littleFill R.L)
        ((criticalIter d q.1)^[j] ''littleFill R.L))∧
      (∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d (n+1) q.1 V a)∧
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧
        J ''littleFill R.L=filledJuliaSet d q.2∧
      ∃O:Set ℂ,IsOpen O∧littleFill R.L⊆O∧
        (∀z∈O,J ((criticalIter d q.1)^[n+1] z)=criticalIter d q.2 (J z))∧
        (∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ J z)}

theorem actual_eligible_graph_compact {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {ν:ℝ}(hν:0<ν)(hHeight:CorrectedMeasuredHeightBound d ν)
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(L:ℝ)(Up:Set ℂ)(a:ℂ)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1):
    IsCompact (ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y):=by
  let E:=ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y
  let A:=coeffScale d n σ
  have hA:Continuous A:=coeff_scale_continuous d n σ
  have hClosed:IsClosed E:=by
    apply IsSeqClosed.isClosed
    intro q q₀ hq hLim
    have hc: Tendsto (fun j=>(q j).1) atTop (𝓝 q₀.1):=continuous_fst.continuousAt.tendsto.comp hLim
    have hy: Tendsto (fun j=>(q j).2) atTop (𝓝 q₀.2):=continuous_snd.continuousAt.tendsto.comp hLim
    have hData(j:ℕ): (q j).2∈Y∧(q j).1∈closure (X.openClass d (n+1) A L Up a)∧
      ∃W:Weak d (n+1) A (X.nr d (n+1) A) X.R L Up X.Q X.H (closure X.W) a (q j).1,
      ∃R:MarkedReturnData d (n+1) (q j).1,R.L.U=W.source.E∧R.L.V=W.source.V∧(q j).1∈multibrotSet d∧
        (∀i<n+1,∀k<n+1,i≠k→Disjoint ((criticalIter d (q j).1)^[i] ''littleFill R.L)
          ((criticalIter d (q j).1)^[k] ''littleFill R.L))∧
        (∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d (n+1) (q j).1 V a)∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧J ''littleFill R.L=filledJuliaSet d (q j).2∧
        ∃O:Set ℂ,IsOpen O∧littleFill R.L⊆O∧
          (∀z∈O,J ((criticalIter d (q j).1)^[n+1] z)=criticalIter d (q j).2 (J z))∧
          (∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ J z):=hq j
    have hYa(j:ℕ):(q j).2∈Y:=(hData j).1
    have hQa(j:ℕ):(q j).1∈closure (X.openClass d (n+1) A L Up a):=(hData j).2.1
    choose W R hRU hRV hM hSep hLink J β hJ hJ0 hImg O hO hKO hConj hAE using fun j=>(hData j).2.2
    have hY₀:q₀.2∈Y:=hY.isClosed.mem_of_tendsto hy (Eventually.of_forall hYa)
    have hc₀:q₀.1∈closure (X.openClass d (n+1) A L Up a):=
      isClosed_closure.mem_of_tendsto hc (Eventually.of_forall hQa)
    obtain ⟨W₀⟩:=actual_model_chart_weak_of_closure hd hp X A hA L Up hc₀
    obtain ⟨b,B,C,ρ,hb,hB,hC,hρ,hρ1,hFrame⟩:=actual_uniform_original_linked_corridor_frames hd hν hHeight
    have hEvery(j:ℕ):∃T:CorridorFrame d Y b B C ρ,∃R':MarkedReturnData d (n+1) (q j).1,
        let α:=A (q j).1
        α≠0∧T.P=actualReturn d n σ (q j).1∧T.a=(q j).2∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill (R j).L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d (q j).1)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) (q j).1 U a):=
      hFrame le_rfl le_rfl le_rfl le_rfl (by omega:2≤n+1) hσ (hM j) (R j) (hSep j) (hLink j)
        (hYa j) (J j) (β j) (hJ j) (hJ0 j) (hImg j) (hO j) (hKO j) (hConj j) (hAE j)
    choose T R' hSc hPoly hLabel hFU hFV hK hSame hRoom hPhase hLinked using hEvery
    have hPoly':∀j,(T j).P=normalizedReturn d (n+1) A (q j).1:=hPoly
    have hTrap(j:ℕ):fill (T j).L⊆closure X.W:=by
      rw[hK j,hSame j]
      rintro _ ⟨z,hz,rfl⟩
      apply (W j).trap z
      rw[←hRU j]
      exact littleFill_subset_U (R j).L hz
    let l:Ultrafilter ℕ:=hyperfilter ℕ
    have hl:(l:Filter ℕ)≤atTop:=Nat.hyperfilter_le_atTop
    have hy':Tendsto (fun j=>(T j).a) l (𝓝 q₀.2):=
      (hy.mono_left hl).congr (fun j=>(hLabel j).symm)
    obtain ⟨R₀,hRU₀,hRV₀,hM₀,hSep₀,hLink₀,J₀,β₀,hJ₀,hJ₀0,hImg₀,O₀,hO₀,hKO₀,hConj₀,hAE₀⟩:=
      actual_weak_corridor_eligible_graph_limit l hd (by omega:0<n+1) hY hYM hClass hb hB hC.le hρ hρ1
        X A hA W₀ (hc.mono_left hl) T hy' hPoly' hTrap
    exact ⟨hY₀,hc₀,W₀,R₀,hRU₀,hRV₀,hM₀,hSep₀,hLink₀,J₀,β₀,hJ₀,hJ₀0,hImg₀,O₀,hO₀,hKO₀,hConj₀,hAE₀⟩
  have hBound:E⊆closedBall (0:ℂ) 4×ˢY:=by
    intro q hq
    have hh:q.2∈Y∧q.1∈closure (X.openClass d (n+1) A L Up a)∧
      ∃W:Weak d (n+1) A (X.nr d (n+1) A) X.R L Up X.Q X.H (closure X.W) a q.1,True:=by
      obtain ⟨hYq,hQq,W,_⟩:=hq
      exact ⟨hYq,hQq,W,trivial⟩
    obtain ⟨hYq,_,W,_⟩:=hh
    exact ⟨mem_closedBall_zero_iff.2 W.param.le,hYq⟩
  exact ((isCompact_closedBall (0:ℂ) 4).prod hY).of_isClosed_subset hClosed hBound
end GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
