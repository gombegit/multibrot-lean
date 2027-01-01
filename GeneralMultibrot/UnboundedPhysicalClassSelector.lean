/- The common physical Entry class contains every actual named Full
admitting a bounded record chain. Choice of analytic marks is unique
on the physical disk by the radial identity theorem. -/
module
public import GeneralMultibrot.UnboundedActualEntryComplete
public import GeneralMultibrot.UnboundedPhysicalFullPhasePeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualSibling19
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (Sat Disks diskRad sJ)
open ParamRays (Full dp)
open UnboundedActualDelayChain UnboundedCenterIntegerIndex
open UnboundedActualCenterFrame CenterPhaseDynamics CenterContactDynamics
open ActualDynamicalRayOrder ActualMovingDepthFamily ActualRayReturnOrder
open ActualLogRayDepth UnboundedDiskMetric
open SatelliteChains (UU)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1800000

/-- All physical membership facts: no Entry or length hypothesis. -/
def PhysicalWitness (Q₀:ℕ) (Z:Sat C Λ) (D:Disks Z):Prop:=
    (∃ Q:ℕ,Q₀≤Q∧2≤Q∧Z.U=UU Q∧
      Chain Deg.d Q Z.Z.n (D.W 1 0)∧
      (∀i:ℤ,D.W i 0=orbitPoint Deg.d (D.W 1 0) 0 (idx Z.Z.n i))∧
      ∃ p:ℕ,∃ b:ℂ,Z.Z.n=Z.Z.k*p∧b∈phaseContacts Deg.d (D.W 1 0) Z.Z.n 1∧
        ExactPeriodicPoint Deg.d (D.W 1 0) b p) ∧
    ∀ i:ℤ,∃ θ:ℝ,θ∈landingAngles Deg.d Deg.hd (D.W 1 0) (D.B i 0)∧
      (phaseAngle θ)^(Deg.d^Z.Z.n)=phaseAngle θ∧
      (∀ t:ℝ,Z.R.diskPt i t 0=dynamicalDepthPoint Deg.d Deg.hd (D.W 1 0) θ t)∧
      ∃ j:ℕ,j<Z.Z.n∧D.B i 0∈phaseContacts Deg.d (D.W 1 0) Z.Z.n j

def physicalClass (Q₀:ℕ) : Set (Sat C Λ):={Z|∃ D:Disks Z,PhysicalWitness Q₀ Z D}

noncomputable def physicalClassDisks (Q₀:ℕ) (Z:Sat C Λ)
    (hZ:Z∈physicalClass Q₀):Disks Z:=Classical.choose hZ

theorem physical_class_ray (Q₀:ℕ):
    PhysicalRayClass (C:=C) (Λ:=Λ) (physicalClassDisks Q₀) Q₀ := by
  constructor
  · intro Z hZ
    exact (Classical.choose_spec hZ).1
  · intro Z hZ i
    exact (Classical.choose_spec hZ).2 i

theorem physical_witness_from_full (X:Full C Λ)(D:Disks X.sat)
    {Q₀ Q:ℕ}(hQ₀:Q₀≤Q)(hQ:2≤Q)(hU:X.U=UU Q)
    {c:ℂ}(hChain:Chain Deg.d Q X.n c)
    (hW:∀ i:ℤ,D.W i 0=orbitPoint Deg.d c 0 (idx X.n i))
    (hContact:∃ p:ℕ,∃ b:ℂ,X.n=X.k*p∧b∈phaseContacts Deg.d c X.n 1∧ExactPeriodicPoint Deg.d c b p)
    (A:HyperbolicMultiplierChart Deg.d X.n c)(hA0:A.ψ 0=c)
    (hRad:∀ J:ℝ,0<J→(sJ J).re<Λ→X.Y.ψ (Real.exp (-1/J))=A.ψ (diskRad J))
    (hR:∀ i t ζ,X.R.diskPt i t ζ=logRay Deg.d Deg.hd (A.ψ ζ) (dp (X.θ i) t))
    (hLand:∀ i,X.θ i∈landingAngles Deg.d Deg.hd c (D.B i 0))
    (hB:∀ i:ℤ,∃ j:ℕ,j<X.n∧D.B i 0∈phaseContacts Deg.d c X.n j):
    PhysicalWitness Q₀ X.sat D := by
  have hn2:2≤X.n:=X.Y.two_le.trans (ActualSiblingFam.k_le_n X.Y.toCyc)
  have hW1:D.W 1 0=c:=by rw [hW,idx_one hn2];simp [orbitPoint,criticalIter,show Deg.d≠0 by have:=Deg.hd;omega]
  have hPer:=actual_full_portrait_period X A hRad hR
  refine ⟨?_,?_⟩
  · rw [hW1]
    exact ⟨Q,hQ₀,hQ,hU,hChain,hW,hContact⟩
  · intro i
    rw [hW1]
    refine ⟨X.θ i,hLand i,hPer i,?_,hB i⟩
    intro t
    change X.R.diskPt i t 0=_
    rw [hR,hA0]
    exact physical_depth_eq

theorem physical_witness_membership {Q₀:ℕ}{Z:Sat C Λ}{D:Disks Z}
    (h:PhysicalWitness Q₀ Z D):Z∈physicalClass Q₀:=⟨D,h⟩

theorem chosen_physical_center_marks {Q₀:ℕ}{Z:Sat C Λ}(hZ:Z∈physicalClass Q₀)
    (D:Disks Z):
    (∀ i:ℤ,(physicalClassDisks Q₀ Z hZ).W i 0=D.W i 0)∧
    (∀ i:ℤ,(physicalClassDisks Q₀ Z hZ).B i 0=D.B i 0):=
  physical_disks_center_unique _ D

end GeneralMultibrot.ActualSibling19
