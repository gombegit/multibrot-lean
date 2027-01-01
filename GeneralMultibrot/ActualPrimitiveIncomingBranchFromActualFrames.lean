/- Actual original/recovered frame sequence supplies a genuine
incoming recenter branch after ordinary subsequence selection.
The limit has the same original linked parameter and its exact
physical little fill by actual marked-return uniqueness. Uniform
QC and positive conjugacy room are retained from the actual frame
limit; no chosen representative or assumed relabeling. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakCorridorEligibleExteriorGeometryUniformQC
public import GeneralMultibrot.ActualPrimitiveUltrafilterJointSubsequence
public import GeneralMultibrot.ActualPrimitiveIncomingBranchFromActualCorrectedGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakCorridorEligibleExteriorGeometryUniformQC
open GeneralMultibrot.ActualPrimitiveIncomingBranchFromActualCorrectedGeometry
open GeneralMultibrot.ActualPrimitiveUltrafilterJointSubsequence
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualPrimitiveIncomingBranchFromActualFrames
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_incoming_branch_from_actual_frames
    {d p:ℕ}(hd:2≤d)(hp:0<p){Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    {g₀:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g₀ M U)
    (A:ℂ→ℂ)(hA:Continuous A){Lcap:ℝ}{Up:Set ℂ}{a₀ c₀ y:ℂ}
    (W:Weak d p A (X.nr d p A) X.R Lcap Up X.Q X.H (closure X.W) a₀ c₀)
    (hy0:y≠0)
    {c:ℕ→ℂ}(hc:Tendsto c atTop (𝓝 c₀))
    (T:ℕ→CorridorFrame d Y b B C ρ)
    (hy:Tendsto (fun j=>(T j).a) atTop (𝓝 y))
    (hPoly:∀j,(T j).P=normalizedReturn d p A (c j))
    (hOldTrap:∀j,fill (T j).L⊆closure X.W)
    (R₂:MarkedReturnData d p c₀)
    {K₂ N₂:Set ℂ}(hScaled₂:(fun z:ℂ=>A c₀*z) ''littleFill R₂.L=K₂)
    (hN₂:IsOpen N₂)(hKN₂:K₂⊆N₂)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hMapH:H ''filledJuliaSet d y=K₂)
    (hConjH:∀z,H z∈N₂→normalizedReturn d p A c₀ (H z)=H (criticalIter d y z))
    (hAEH:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {V:Set ℂ}{q:ℕ→Tan d V}
    (hq:∀j,EqOn (fn (q j)) (normalizedReturn d p A (c j)) V):
    ∃φ:ℕ→ℕ,StrictMono φ∧Nonempty
      (IncomingBranch d hd y (fun j=>(T (φ j)).a) H V (fun j=>q (φ j))):=by
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have hl:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  obtain ⟨P,L₀,H₁,β₁,N,hEq,hPLim,hH₁,hH10,hHMap,hN,hKN,hNU,hConj₁,hAE₁,hKupper,Jraw,hRawExt,
    Δ,hΔ,J,β,ξ,hξ,hJ,hJK,hJ0,hJMap,hJAE,hJRoom,hJConj,hRawJoint,hRawInv,
    R₁,hRU,hRV,hcM,hExact,hPhase,hLink⟩:=
    actual_weak_corridor_eligible_exterior_geometry_uniform_QC l hd hp hY hYM hClass
      hb hB hC hρ hρ1 X A hA W (hc.mono_left hl) T (hy.mono_left hl) hPoly hOldTrap
  obtain ⟨φ,hφ,hJoint,hInv⟩:=actual_ultrafilter_joint_subsequence l hl hRawJoint hRawInv
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).mem_of_tendsto hy
    (Eventually.of_forall fun j=>hYM (T j).label)
  have hTrueConj:∀z∈N,H₁ (normalizedReturn d p A c₀ z)=criticalIter d y (H₁ z):=by
    intro z hz
    rw[←hEq (hNU hz)]
    exact hConj₁ z hz
  have hTrueJ:∀j z,greenPotential d (T (φ j)).a (J (φ j) z)<ξ→
      J (φ j) (normalizedReturn d p A (c (φ j)) z)=criticalIter d (T (φ j)).a (J (φ j) z):=by
    intro j z hz
    rw[←hPoly (φ j)]
    exact hJConj (φ j) z hz
  refine ⟨φ,hφ,?_⟩
  exact actual_incoming_branch_from_corrected_geometry hd hp hcM hyM hy0
    (fun j=>hYM (T (φ j)).label) W.scale R₁ R₂ hExact hScaled₂ hN hN₂ hKN hKN₂
    hH₁ hH hH10 hH0 hHMap hMapH hTrueConj hConjH hAE₁ hAEH hΔ hξ
    (fun j=>hJ (φ j)) (fun j=>hJK (φ j)) (fun j=>hJ0 (φ j))
    (fun j=>hJMap (φ j)) (fun j=>hJAE (φ j)) hTrueJ hRawExt hJoint hInv
    (fun j=>hq (φ j))
end GeneralMultibrot.ActualPrimitiveIncomingBranchFromActualFrames
