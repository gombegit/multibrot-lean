/- Recovery source: synchronize actual full original-label flows at
different inflation times through the genuine nested inclusions.
The chosen initial inverse marks are retained, so every earlier
physical unit-length test refers to the same original vertical leaf.
No degree bound for the nonproper inclusion is asserted. -/
module
public import GeneralMultibrot.ActualALFullMeasuredLiftFlow
public import GeneralMultibrot.ActualALMarkedInitialTimeTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualALCoherentEscapeInitialData GeneralMultibrot.ActualALFullMeasuredLiftFlow
namespace GeneralMultibrot.ActualALCoherentMeasuredTimeFlow
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {Y₀ Y₁ Y₂ K₀ K₁ K₂:Set ℂ}
variable (A₀:FilledEnd Y₀ K₀)(A₁:FilledEnd Y₁ K₁)(A₂:FilledEnd Y₂ K₂)
variable (J₁:NestedInclusion A₁ A₀)(J₂:NestedInclusion A₂ A₀)(I:NestedInclusion A₂ A₁)
variable {p m:ℕ}[NeZero p](C:Fin p→Set ℂ)
variable (hK:K₀⊆K₁)(hC:∀i,C i⊆K₀)
variable {X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}(e f:Fin m→Option (Fin p))
variable (Q₁:HorizontalInitialData A₁ A₀ J₁ C e f (X:=X) (q:=q))
variable (Q₂:HorizontalInitialData A₂ A₀ J₂ C e f (X:=X) (q:=q))
variable (hComm:EqOn (J₁.G∘I.G) J₂.G A₂.D)
variable (hStart:∀i k,e i=some k→∀x∈Ioo 0 (X i),∀O∈𝓝ˢ (A₀.H ''C k),
  ∀ᶠ t:ℝ in 𝓝[>] 0,q i (linePt x t)∈O)

include hK hC hComm hStart in
theorem actual_horizontal_time_transfer(i:Fin m)(hi:horizontal e f i):
    (Q₂.Lift i).Good⊆(Q₁.Lift i).Good∧
    EqOn (I.G∘(Q₂.Lift i).endpoint) (Q₁.Lift i).endpoint (Q₂.Lift i).Good:=by
  let k:=nearPhase e i
  have hk:e i=some k:=actual_near_phase e f i hi
  have hs:=actual_AL_coherent_low_seeds A₀ A₁ A₂ J₁ J₂ I hK (hC k)
    (Q₁.Lift i) (Q₂.Lift i) (Q₁.seed i hi) (Q₂.seed i hi) (hStart i k hk)
  exact actual_AL_initial_lift_time_transfer A₀ A₁ A₂ J₁ J₂ I
    (Q₁.Lift i) (Q₂.Lift i) hComm (Q₁.low i hi) (Q₂.low i hi) hs

include hK hC hComm hStart in
/-- A completed later leaf remains exactly completed on the
whole positive-height earlier leaf, whose measured F.pos is
the actual inclusion of the same later point. -/
theorem actual_earlier_measured_position (F₁:ActualOriginalFlow Q₁.Lift)(F₂:ActualOriginalFlow Q₂.Lift)
    (ell:Fin m×ℝ)(hi:horizontal e f ell.1)
    (hComplete:∀t∈Ioo (0:ℝ) 1,linePt ell.2 t∈(Q₂.Lift ell.1).Good):
    (∀t∈Ioo (0:ℝ) 1,linePt ell.2 t∈(Q₁.Lift ell.1).Good)∧
    ∀t∈Ioo (0:ℝ) 1,F₁.F.pos (ell,t)=I.G (F₂.F.pos (ell,t)):=by
  have hT:=actual_horizontal_time_transfer A₀ A₁ A₂ J₁ J₂ I C hK hC e f Q₁ Q₂ hComm hStart ell.1 hi
  refine ⟨fun t ht=>hT.1 (hComplete t ht),?_⟩
  intro t ht
  rw[F₁.pos ell t (hT.1 (hComplete t ht)),F₂.pos ell t (hComplete t ht)]
  exact (hT.2 (hComplete t ht)).symm

end GeneralMultibrot.ActualALCoherentMeasuredTimeFlow
