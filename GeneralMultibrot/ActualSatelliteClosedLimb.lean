/- Genuine whole parameter limb defined by its two actual landed rays.
The complete closed limb is a compact continuum; it avoids the parent
hyperbolic component and every other point of its closure, once the
actual strict parent/child wake separation is supplied. -/
module
public import GeneralMultibrot.ActualParameterRaySectors
public import GeneralMultibrot.SatelliteRayPaths
public import GeneralMultibrot.ActualCharacteristicParameterWake
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualSatelliteClosedLimb
open ActualParameterRaySectors ActualParameterSectorSeparation ActualParameterShiftedModel
open ActualDynamicalRayOrder ActualCharacteristicParameterWake ParameterRaysCore
set_option maxHeartbeats 1700000

def Cut {d:ℕ}(E:ExteriorData d)(α β:ℝ)(r:ℂ):Set ℂ:=
  actualClosedParameterRay E α r∪actualClosedParameterRay E β r
def Wake {d:ℕ}(E:ExteriorData d)(α β:ℝ)(r a:ℂ):Set ℂ:=
  connectedComponentIn (Cut E α β r)ᶜ a
def Limb {d:ℕ}(E:ExteriorData d)(α β:ℝ)(r a:ℂ):Set ℂ:=
  multibrotSet d∩CutTopology.side (Cut E α β r) a

theorem actual_closed_limb {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {α β:ℝ}{r a:ℂ}
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r)):
    IsCompact (Limb E α β r a)∧IsConnected (Limb E α β r a)∧
      Limb E α β r a⊆multibrotSet d∧r∈Limb E α β r a := by
  have hLine:CutTopology.Line (multibrotSet d) (Cut E α β r) r:=by
    unfold Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle α) (norm_phaseAngle β) hA hB
  obtain ⟨hK,hConn⟩:=actual_parameter_wake_connected hd (x:=a) hLine
  refine ⟨hK,hConn,inter_subset_left,?_⟩
  have hr:r∈multibrotSet d∩Cut E α β r:=by rw [hLine.2];exact mem_singleton _
  exact ⟨hr.1,Or.inr hr.2⟩

theorem actual_limb_parent_closure_exclusion {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {α β:ℝ}{r a:ℂ}
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r))
    {H:Set ℂ}(hH:Disjoint H (Wake E α β r a)):
    ∀ b∈closure H,b≠r→b∉Limb E α β r a := by
  have hLine:CutTopology.Line (multibrotSet d) (Cut E α β r) r:=by
    unfold Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle α) (norm_phaseAngle β) hA hB
  have hO:IsOpen (Wake E α β r a):=hLine.1.isOpen_compl.connectedComponentIn
  have hClosure:closure H⊆(Wake E α β r a)ᶜ:=closure_minimal hH.subset_compl_right hO.isClosed_compl
  intro b hb hne hbL
  rcases hbL.2 with hw|hg
  · exact (hClosure hb) hw
  · have he:b∈multibrotSet d∩Cut E α β r:=⟨hbL.1,hg⟩
    rw [hLine.2] at he
    exact hne he

theorem actual_nested_closed_limb_wake {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {α β γ δ:ℝ}{v r a b:ℂ}
    (hα:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 v))
    (hβ:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 v))
    (hγ:Tendsto (ParameterRaysCore.rayPt E (phaseAngle γ)) (𝓝[>]0) (𝓝 r))
    (hδ:Tendsto (ParameterRaysCore.rayPt E (phaseAngle δ)) (𝓝[>]0) (𝓝 r))
    {H:Set ℂ}(hHC:IsPreconnected H)(hHM:H⊆multibrotSet d)(ha:a∈H)
    (hAttach:r∈closure H)(hvH:v∉H)(hvCl:v∈closure H)(hvr:v≠r)
    (hOutside:Disjoint H (Wake E γ δ r b)):
    Limb E γ δ r b⊆Wake E α β v a := by
  obtain ⟨hComp,hConn,hM,hr⟩:=actual_closed_limb hd E hγ hδ
  have hvN:=actual_limb_parent_closure_exclusion hd E hγ hδ hOutside v hvCl hvr
  have hSub:=SatelliteRayPaths.copy_subset_actual_wake hd E (norm_phaseAngle α) (norm_phaseAngle β)
    hα hβ hHC hConn.isPreconnected hHM hM ha ⟨hr,hAttach⟩ hvH hvN
  unfold Wake Cut
  rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
  exact hSub

end GeneralMultibrot.ActualSatelliteClosedLimb
