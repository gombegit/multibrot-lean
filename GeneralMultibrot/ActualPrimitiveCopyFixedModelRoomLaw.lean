/- Source-only stronger actual near-class sequence recovery consumer, retaining literal inner and target room for fixed hybrid charts. The measured width
premise is on the literal complete canonical diagram of the
corrected real finite-horizon map. Every other input concerns the
given original returns or the actual normalized boundary hybrid
limit. The source does not assume connected original approximants
and does not straighten the globally repeatedly corrected map. -/
module
public import GeneralMultibrot.ActualPrimitiveDegreeUniformCopyRoomRecovery
public import GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
public import GeneralMultibrot.ActualPrimitiveMeasuredRecoveryRoomSample
public import GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
public import GeneralMultibrot.ActualPrimitiveRecoveredSampleLimit
public import GeneralMultibrot.ActualPrimitiveNearClassCycleBundle
public import GeneralMultibrot.ActualPrimitivePseudoCompleteDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical BigOperators
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveNearClassCycleBundle
open GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitivePseudoCompleteDiagram
open GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
open GeneralMultibrot.ActualPrimitiveRecoveredSampleLimit
open GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveMeasuredRecoveryRoomSample
open GeneralMultibrot.ActualPrimitiveCopyRoomRecovery
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
namespace GeneralMultibrot.ActualPrimitiveCopyFixedModelRoomLaw
set_option maxHeartbeats 5000000

def CopyUniformRoomLaw (d:ℕ)(hd:2≤d)(K:Set ℂ)(δ b B ρ r C:ℝ):Prop:=
      ∀{p:ℕ→ℕ}(hp:∀j,2≤p j){c Z a₀:ℕ→ℂ}
      (D:∀j,AdmissibleSource d (p j) (c j))
      (hE:∀j,(D j).E=connectedComponentIn (((criticalIter d (c j))^[p j])⁻¹'(D j).V) 0)
      (hVb:∀j,IsBounded (D j).V)(hVf:∀j,IsPreconnected (D j).Vᶜ)
      (hZ:∀j,Z j=(criticalIter d (c j))^[p j] 0)(hZ0:∀j,Z j≠0)
      {N:Set ℂ}(hN:IsOpen N)(hNc:IsPreconnected N)(hKN:K⊆N)
      (hScale:∀j,∀z∈N,Z j*z∈(D j).E)
      {g:ℂ→ℂ}(hg:ContinuousOn g N)
      (hConv:TendstoLocallyUniformlyOn
        (fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j) g atTop N)
      {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d a)
      (hConj:∀z∈K,J (g z)=criticalIter d a (J z))
      (hLink:∀j,Linked d (p j) (c j) (D j).E (a₀ j))
      (hCopy:∀ᶠ j in atTop,Nonempty (PrimitiveCopyMember (p:=p j) hd (a₀ j))),
      (∀ᶠ j in atTop,∃S:Sample d (p j) (c j) (Z j) (a₀ j) K b B ρ r,
        S.source.V⊆ball (0:ℂ) 8∧
        (∀z∈(fun x:ℂ=>Z j*x) ''K,
          ball z (δ*Metric.diam ((fun x:ℂ=>Z j*x) ''K))⊆S.source.E)∧
        Metric.diam S.source.V≤C*Metric.diam ((fun x:ℂ=>Z j*x) ''K))∧
      ∃P:ℂ→ℂ,∃L:RecoveryFrame d P,
        K⊆L.U∧K⊆L.source.φ ''closedBall (0:ℂ) r∧
        fill L=K∧EqOn P g (L.U∩N)


/-- The literal room radius and target cap are chosen only from
the degree, before any model or chart is selected. The sample
compactness constants may then use the fixed model diameter. -/
theorem actual_degree_uniform_fixed_copy_model_room_law {d:ℕ}(hd:2≤d):
    ∃δ C:ℝ,0<δ∧0<C∧
      ∀{K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)
      (hFull:IsPreconnected Kᶜ)(hNon:K.Nontrivial)(hK0:0∈K),
      ∃b B ρ r:ℝ,0<b∧0<B∧ρ<1∧r<1∧CopyUniformRoomLaw d hd K δ b B ρ r C:=by
  obtain ⟨δ,C,hδ,hC,hRoom⟩:=actual_degree_uniform_copy_room_recovery_constants hd
  refine ⟨δ,C,hδ,hC,?_⟩
  intro K hK hConn hFull hNon hK0
  obtain ⟨b,B,ρ,r,hb,hB,hρ,hr,hLaw⟩:=hRoom (Metric.diam_pos hNon hK.isBounded)
  refine ⟨b,B,ρ,r,hb,hB,hρ,hr,?_⟩
  intro p hp c Z a₀ D hE hVb hVf hZ hZ0 N hN hNc hKN hScale g hg hConv a J hJ0 hJ hConj hLink hCopy
  exact hLaw hp D hE hVb hVf hZ hZ0 rfl hK hConn hFull hNon hK0 hN hNc hKN
    hScale hg hConv hJ0 hJ hConj hLink hCopy

end GeneralMultibrot.ActualPrimitiveCopyFixedModelRoomLaw
