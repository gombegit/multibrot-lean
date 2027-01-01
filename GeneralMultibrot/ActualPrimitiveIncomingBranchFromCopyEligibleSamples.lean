/- Actual eligible sample sequence from the SAME original primitive
copy and old Weak chart. The already established degree-only copy
frame provider gives actual normalized original returns and exact
old traps. This is the literal incoming branch input for weighted
finite-sample recentering, with no global height hypothesis. -/
module
public import GeneralMultibrot.ActualPrimitiveIncomingBranchFromActualFrames
public import GeneralMultibrot.ActualPrimitiveWeakCopyCorridorCompactGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveIncomingBranchFromActualFrames
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitiveOriginalCopyLinkedCorridorFrameProvider
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
namespace GeneralMultibrot.ActualPrimitiveIncomingBranchFromCopyEligibleSamples
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_incoming_branch_from_copy_eligible_samples
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(L:ℝ)(Up:Set ℂ)(a:ℂ)
    (Copy:PrimitiveCopyMember (p:=n+1) hd a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀ y:ℂ}(hy0:y≠0)
    {c labels:ℕ→ℂ}(hc:Tendsto c atTop (𝓝 c₀))(hy:Tendsto labels atTop (𝓝 y))
    (hΓ:∀j,(c j,labels j)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y)
    (W:Weak d (n+1) (coeffScale d n σ) (X.nr d (n+1) (coeffScale d n σ))
      X.R L Up X.Q X.H (closure X.W) a c₀)
    (R₂:MarkedReturnData d (n+1) c₀)
    {K₂ N₂:Set ℂ}(hScaled₂:(fun z:ℂ=>coeffScale d n σ c₀*z) ''littleFill R₂.L=K₂)
    (hN₂:IsOpen N₂)(hKN₂:K₂⊆N₂)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hMapH:H ''filledJuliaSet d y=K₂)
    (hConjH:∀z,H z∈N₂→normalizedReturn d (n+1) (coeffScale d n σ) c₀ (H z)=H (criticalIter d y z))
    (hAEH:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {V:Set ℂ}{q:ℕ→Tan d V}
    (hq:∀j,EqOn (fn (q j)) (normalizedReturn d (n+1) (coeffScale d n σ) (c j)) V):
    ∃φ:ℕ→ℕ,StrictMono φ∧Nonempty
      (IncomingBranch d hd y (labels∘φ) H V (q∘φ)):=by
  let A:=coeffScale d n σ
  have hA:Continuous A:=coeff_scale_continuous d n σ
  have hData(j:ℕ):labels j∈Y∧c j∈closure (X.openClass d (n+1) A L Up a)∧
      ∃Wj:Weak d (n+1) A (X.nr d (n+1) A) X.R L Up X.Q X.H (closure X.W) a (c j),
      ∃R:MarkedReturnData d (n+1) (c j),R.L.U=Wj.source.E∧R.L.V=Wj.source.V∧c j∈multibrotSet d∧
        (∀i<n+1,∀k<n+1,i≠k→Disjoint ((criticalIter d (c j))^[i] ''littleFill R.L)
          ((criticalIter d (c j))^[k] ''littleFill R.L))∧
        (∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d (n+1) (c j) V a)∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧J ''littleFill R.L=filledJuliaSet d (labels j)∧
        ∃O:Set ℂ,IsOpen O∧littleFill R.L⊆O∧
          (∀z∈O,J ((criticalIter d (c j))^[n+1] z)=criticalIter d (labels j) (J z))∧
          (∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ J z):=hΓ j
  choose Wj R hRU hRV hM hSep hLink J β hJ hJ0 hImg O hO hKO hConj hAE using fun j=>(hData j).2.2
  obtain ⟨b,B,C,ρ,hb,hB,hC,hρ,hρ1,hFrame⟩:=actual_uniform_original_copy_linked_corridor_frames hd
  have hEvery(j:ℕ):∃T:CorridorFrame d Y b B C ρ,∃R':MarkedReturnData d (n+1) (c j),
      let α:=A (c j)
      α≠0∧T.P=actualReturn d n σ (c j)∧T.a=labels j∧
      T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
      fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill (R j).L∧
      R'.L.V⊆ball (0:ℂ) 8∧
      (∀i,0 < i → i<n+1→Disjoint ((criticalIter d (c j))^[i] ''R'.L.U) R'.L.V)∧
      (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) (c j) U a):=
    hFrame le_rfl le_rfl le_rfl le_rfl (by omega:2≤n+1) hσ (hM j) (R j) (hSep j) (hLink j) Copy
      (hData j).1 (J j) (β j) (hJ j) (hJ0 j) (hImg j) (hO j) (hKO j) (hConj j) (hAE j)
  choose T R' hSc hPoly hLabel hFU hFV hK hSame hRoom hPhase hLinked using hEvery
  have hPoly':∀j,(T j).P=normalizedReturn d (n+1) A (c j):=hPoly
  have hTrap(j:ℕ):fill (T j).L⊆closure X.W:=by
    rw[hK j,hSame j]
    rintro _ ⟨z,hz,rfl⟩
    apply (Wj j).trap z
    rw[←hRU j]
    exact littleFill_subset_U (R j).L hz
  have hy':Tendsto (fun j=>(T j).a) atTop (𝓝 y):=hy.congr (fun j=>(hLabel j).symm)
  obtain ⟨φ,hφ,hBranch⟩:=actual_incoming_branch_from_actual_frames hd (by omega:0<n+1)
    hY hYM hClass hb hB hC.le hρ hρ1 X A hA W hy0 hc T hy' hPoly' hTrap
    R₂ hScaled₂ hN₂ hKN₂ hH hH0 hMapH hConjH hAEH hq
  have hLabels:(fun j=>(T (φ j)).a)=labels∘φ:=funext (fun j=>hLabel (φ j))
  exact ⟨φ,hφ,hLabels ▸ hBranch⟩
end GeneralMultibrot.ActualPrimitiveIncomingBranchFromCopyEligibleSamples
