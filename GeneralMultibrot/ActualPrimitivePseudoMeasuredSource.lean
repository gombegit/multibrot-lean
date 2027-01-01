/- Actual corrected canonical source leaf record and primary buffer.
All physical leaf positions are original holomorphic foliation, while
the corrected iterate governs only the marked finite source domains.
The final measured witness is constructed from genuine finite contacts. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoEnlargedPrimary
public import GeneralMultibrot.ActualPrimitivePseudoPrimaryBufferProvider
public import GeneralMultibrot.ActualPrimitivePseudoGoodLeaves
public import GeneralMultibrot.ActualPrimitiveRetainedAssemblyRecovery
public import GeneralMultibrot.PrimitiveQuantitative
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped ENNReal Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoEnlargedPrimary GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "n"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[n]
variable {K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O.U K) (physicalF O.U K) P h)
    (L:LowSystem H)(C:PhysicalHoles O.U K)
variable {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
variable {q:ℕ}(e:Fin q≃M.level (τ*p))
local notation "Uₙ"=>F₀⁻¹' O.U
variable {Pₛ:Option (Fin q)→ℂ→ℂ}{hₛ:Option (Fin q)→ℝ}
variable (Hₛ:Sys (physicalDomain (((criticalIter d c∘φ)^[(τ*p)])⁻¹' O.U) (fun i:Fin q=>closure (e i).val))
    (physicalF (((criticalIter d c∘φ)^[(τ*p)])⁻¹' O.U) (fun i:Fin q=>closure (e i).val)) Pₛ hₛ)
    (Ex:EndExhaustion (U:=(((criticalIter d c∘φ)^[(τ*p)])⁻¹' O.U)) (K:=fun i:Fin q=>closure (e i).val) Pₛ hₛ)
variable (Lₛ:LowSystem Hₛ)

def pseudoPrimaryIndex {Λ:Type}(start:Λ→ZMod p)(ℓ:Λ):Fin q:=
  e.symm ((M.actualTower hd).prim n (start ℓ))

/-- Literal measured source leaf data, with exact physical class
walks and no arbitrary source count or measure assumption. -/
structure PseudoWalkData where
  Leaf:Type
  [mLeaf:MeasurableSpace Leaf]
  μ:Measure Leaf
  [finμ:IsFiniteMeasure μ]
  noatom:∀ℓ,μ {ℓ}=0
  start:Leaf→ZMod p
  g:Leaf→ℝ→ℂ
  W:∀ℓ:Leaf,PhysicalWalk (U:=(((criticalIter d c∘φ)^[τ*p]) ⁻¹' O.U)) (K:=(fun i:Fin q=>closure (e i).val))
    (e ⁻¹' range ((M.actualTower hd).prim (τ*p))) (g ℓ) (pseudoPrimaryIndex (τ:=τ) hd e start ℓ)
  mass:μ.real univ=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j
  smooth:∀ℓ,DifferentiableOn ℝ (g ℓ) (Ioo (0:ℝ) 1)
  smooth_deriv:∀ℓ,ContinuousOn (deriv (g ℓ)) (Ioo (0:ℝ) 1)
  flow:GeneralMultibrot.PrimitiveQuantitative.Flow μ (volume.restrict (((criticalIter d c∘φ)^[τ*p]) ⁻¹' O.U)) (ENNReal.ofReal (1:ℝ))
  pos:∀ℓ t,t∈Ioo (0:ℝ) 1→ g ℓ t∈(((criticalIter d c∘φ)^[τ*p]) ⁻¹' O.U)→ flow.pos (ℓ,t)=g ℓ t
  vel:∀ℓ t,t∈Ioo (0:ℝ) 1→ g ℓ t∈(((criticalIter d c∘φ)^[τ*p]) ⁻¹' O.U)→ flow.speed (ℓ,t)=‖deriv (g ℓ) t‖ₑ
attribute [instance] PseudoWalkData.mLeaf PseudoWalkData.finμ


end GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
