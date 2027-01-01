/- The literal Side E-family is chosen at each depth once
using a true fixed model terminal connector. For every
comparison horizon, use one patched/calibrated F at the SAME
fixed high level, the actual Q-dependent terminal packets,
and the exact original ray phase limits. Then compare the
fixed E-family by the true proper one-puncture disk class.
No horizon-dependent redefinition of E or high base. -/
module
public import GeneralMultibrot.ActualB13AllDepthOriginalTerminalPaths
public import GeneralMultibrot.ActualB13FixedTerminalForwardClass
public import GeneralMultibrot.ActualB13JointEFromTruePhaseLimits
public import GeneralMultibrot.ActualB13FixedCalibratedCmpFromTrueRankFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3600000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

structure FixedModelTerminalAt {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)(n:ℕ) where
  g:ℝ→ℂ
  proper:LandedPath (horizonPunctures d c (T.p (n+1)))ᶜ ((T.cell (n+2)).y) (criticalOrbit d c 1) g
  cells:∀i:Fin (T.p (n+1)),MapsTo ((criticalIter d c)^[i.val]∘g) I₁ (towerTerminalCell T (n+1) i)

theorem actual_choose_fixed_model_terminal_at {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ):Nonempty (FixedModelTerminalAt T n):=by
  obtain ⟨g,hg,hCells⟩:=actual_tower_terminal_connector T hc n (fun _=>univ) (fun _=>isOpen_univ) (fun _=>subset_univ _)
  exact ⟨⟨g,hg,fun i=>(hCells i).mono_right inter_subset_right⟩⟩

theorem actual_fixed_model_E_all_depths {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)
    {δ:ℝ}(hδ:0<δ)(A:ℕ→ℝ)
    (hA:∀n,A n∈landingAngles d hd c (T.cell (n+2)).y):
    ∃G:∀n,FixedModelTerminalAt T n,∀n,
      let E:=forwardAccess d c (cat (highPhysicalArm hd c (T.cell (n+2)).y δ 0 (A n)) (G n).g)
      (∀j∈Icc (1:ℕ) (T.p (n+1)),LandedPath (finitePostcritical d c (T.p (n+1)))ᶜ
        (directPhysicalStrip hd c ((d:ℝ)^(j-1)*δ,0)) (criticalOrbit d c j) (E j))∧
      ∀j,1≤j→j<T.p (n+1)→E (j+1)=criticalIter d c∘E j:=by
  let G:∀n,FixedModelTerminalAt T n:=fun n=>Classical.choice (actual_choose_fixed_model_terminal_at T hc n)
  refine ⟨G,?_⟩
  intro n E
  obtain ⟨hPer,_⟩:=GeneralMultibrot.ActualPhaseAFlowerGrowth.actual_next_state_anchor hd (T.qBound (n+1)).1 (T.yPeriod (n+1))
    (T.L (n+1)) (T.L (n+2)) (T.cell (n+1)) (T.cell (n+2))
  have hp:(criticalIter d c)^[T.p (n+1)] ((criticalIter d c)^[0] (T.cell (n+2)).y)=
      (criticalIter d c)^[0] (T.cell (n+2)).y:=hPer.periodic.2
  obtain ⟨hP,hStep,_⟩:=actual_high_arm_forward_family hd hc (T.p_pos (n+1)) hp hδ (A₀:=0) (hA n) (G n).proper
  exact ⟨by simpa only[mul_zero] using hP,hStep⟩

theorem actual_fixed_E_cmp_at_one_depth {d M:ℕ}(hd:2≤d)
    {a b a₀ b₀:ℂ}(ha:a₀∈RepellingInfinite d)(hb:b₀∈RepellingInfinite d)
    {bound:ℕ}{Ba Bb:ℝ}(Ta:Tower hd a₀ bound Ba)(Tb:Tower hd b₀ bound Bb)
    (Ja Jb Q F:ℂ≃ₜℂ)(n:ℕ)(hp:Ta.p (n+1)=Tb.p (n+1))(hM:Ta.p (n+1)≤M)
    (Ga:FixedModelTerminalAt Ta n)(Gb:FixedModelTerminalAt Tb n)
    {r:ℝ}(P:OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q n hp r)
    {δ A:ℝ}(hδ:0<δ)
    (hA:A∈landingAngles d hd a₀ (Ta.cell (n+2)).y)
    (hB:A∈landingAngles d hd b₀ (Tb.cell (n+2)).y)
    (hF:∀k∈Icc (1:ℕ) M,F (criticalOrbit d a₀ k)=criticalOrbit d b₀ k)
    (hOuter:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a₀ (t,θ))=directPhysicalStrip hd b₀ (t,θ))
    {ι:Type}(x y:ι→ℂ)(U:ι→ℝ)
    (hUA:∀i,U i∈landingAngles d hd a₀ (x i))(hUB:∀i,U i∈landingAngles d hd b₀ (y i))
    (hArm:∀i,∀s:ℝ,phaseAngle s=phaseAngle (U i)→Lnd (finitePostcritical d b₀ M)ᶜ
      (F∘highPhysicalArm hd a₀ (x i) δ 0 s) (highPhysicalArm hd b₀ (y i) δ 0 s))
    (e:Fin (Ta.p (n+1))→ι)
    (hx:∀i,x (e i)=(criticalIter d a₀)^[i.val] (Ta.cell (n+2)).y)
    (hy:∀i,y (e i)=(criticalIter d b₀)^[i.val] (Tb.cell (n+2)).y)
    {c:ℂ}(Jorig:ℂ→ℂ)(phase:ι→ℂ)
    (hLimit:∀i,Tendsto (fun t=>globalPhi d hd a₀ (Jorig
      (rayPt (fun p=>globalChi d hd p.1 p.2) c (phase i) t))) (𝓝[>]0) (𝓝 (phaseAngle (U i))))
    (hTrue:∀i:Fin (Ta.p (n+1)),Tendsto (fun t=>globalPhi d hd a₀ (Jorig
      (rayPt (fun p=>globalChi d hd p.1 p.2) c (phase (e i)) t))) (𝓝[>]0)
      (𝓝 (phaseAngle ((d:ℝ)^i.val*A))))
    (hFix:∀i:Fin (Ta.p (n+1)),EqOn F (Ja.symm.trans (Q.trans Jb))
      (((criticalIter d a₀)^[i.val]∘P.g) '' I₁)):
    let M₀:=Ta.p (n+1)
    let Ea:=forwardAccess d a₀ (cat (highPhysicalArm hd a₀ (Ta.cell (n+2)).y δ 0 A) Ga.g)
    let Eb:=forwardAccess d b₀ (cat (highPhysicalArm hd b₀ (Tb.cell (n+2)).y δ 0 A) Gb.g)
    ∀j∈Icc (1:ℕ) M₀,Lnd (finitePostcritical d b₀ M₀)ᶜ (F∘Ea j) (Eb j):=by
  intro M₀ Ea Eb
  have hPos:0<M₀:=Ta.p_pos (n+1)
  have hMk:∀k∈Icc (1:ℕ) M₀,F (criticalOrbit d a₀ k)=criticalOrbit d b₀ k:=
    fun k hk=>hF k ⟨hk.1,hk.2.trans hM⟩
  have hMap:=actual_direct_finite_postcritical_complement_transport F hMk
  have hSub:finitePostcritical d b₀ M₀⊆finitePostcritical d b₀ M:=by
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨k,⟨hk.1,hk.2.trans hM⟩,rfl⟩
  obtain ⟨hPerA,_⟩:=GeneralMultibrot.ActualPhaseAFlowerGrowth.actual_next_state_anchor hd (Ta.qBound (n+1)).1 (Ta.yPeriod (n+1))
    (Ta.L (n+1)) (Ta.L (n+2)) (Ta.cell (n+1)) (Ta.cell (n+2))
  obtain ⟨hPerB,_⟩:=GeneralMultibrot.ActualPhaseAFlowerGrowth.actual_next_state_anchor hd (Tb.qBound (n+1)).1 (Tb.yPeriod (n+1))
    (Tb.L (n+1)) (Tb.L (n+2)) (Tb.cell (n+1)) (Tb.cell (n+2))
  have hpa:(criticalIter d a₀)^[M₀] ((criticalIter d a₀)^[0] (Ta.cell (n+2)).y)=
      (criticalIter d a₀)^[0] (Ta.cell (n+2)).y:=hPerA.periodic.2
  have hpb:(criticalIter d b₀)^[M₀] ((criticalIter d b₀)^[0] (Tb.cell (n+2)).y)=
      (criticalIter d b₀)^[0] (Tb.cell (n+2)).y:=by unfold M₀;rw[hp];exact hPerB.periodic.2
  have hC:=actual_joint_E_from_true_phase_limits hd hPos ha hb hPos hPos hpa hpb hδ le_rfl
    hA hB F (Ja.symm.trans (Q.trans Jb)) Jb hMk hOuter x y U hUA hUB
    (fun i s hs=>(hArm i s hs).mono (compl_subset_compl.2 hSub)) e hx hy Jorig phase hLimit hTrue
    P.properG P.properH P.U P.V P.z P.Dchart P.hz P.mark P.cell P.pathG P.pathH hFix P.sole
  have hGa:=actual_fixed_terminal_forward_class Ta ha n Ga.proper P.properG Ga.cells P.fixedG
  have hBProper:LandedPath (horizonPunctures d b₀ (Tb.p (n+1)))ᶜ (Tb.cell (n+2)).y (criticalOrbit d b₀ 1) P.h:=by
    rw[←hp];exact P.properH
  have hBCells:∀i:Fin (Tb.p (n+1)),MapsTo ((criticalIter d b₀)^[i.val]∘P.h) I₁ (towerTerminalCell Tb (n+1) i):=by
    intro i
    simpa using P.fixedH (Fin.cast hp.symm i)
  have hGb:=actual_fixed_terminal_forward_class Tb hb n Gb.proper hBProper Gb.cells hBCells
  have hGb':LandedPath (horizonPunctures d b₀ M₀)ᶜ (Tb.cell (n+2)).y (criticalOrbit d b₀ 1) Gb.g:=by
    unfold M₀;rw[hp];exact Gb.proper
  have hClassB(i:Fin M₀):Lnd (finitePostcritical d b₀ M₀)ᶜ
      ((criticalIter d b₀)^[i.val]∘Gb.g) ((criticalIter d b₀)^[i.val]∘P.h):=by
    simpa only[Fin.val_cast,←hp] using hGb (Fin.cast hp i)
  have hEa:=actual_fixed_E_class_from_terminal_class hd ha hPos hpa hδ (A₀:=0) hA Ga.proper P.properG hGa
  have hEb:=actual_fixed_E_class_from_terminal_class hd hb hPos hpb hδ (A₀:=0) hB hGb' P.properH hClassB
  intro j hj
  exact (((hEa j hj).comp F.continuous hMap).trans (hC.2.2.2.2 j hj)).trans (hEb j hj).symm

end GeneralMultibrot.ActualNormalizedFilledEnd
