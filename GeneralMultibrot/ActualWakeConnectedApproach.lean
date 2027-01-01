/- Every actual proper parameter-ray pair has a connected one-sided
approach at its common landing. This is Schoenflies on the true ray
pair, not local connectivity of the parameter set. -/
module
public import GeneralMultibrot.RouteSfJ
public import GeneralMultibrot.ActualParameterRaySectors
public import GeneralMultibrot.ActualCharacteristicParameterWake
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.TauCeti.Analysis.Convex.ClusterSet
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualWakeConnectedApproach
open RouteSf
open ParameterRaysCore ActualDynamicalRayOrder ActualCoLandingPeriod
open ActualParameterSectorSeparation ActualParameterShiftedModel
open ActualParameterRaySectors
open ActualCharacteristicParameterWake
open ActualParameterBoettcher
set_option maxHeartbeats 1600000

theorem proper_line_side_half {L:ℝ→ℂ}(hL:IsClosedEmbedding L)
    {a:ℂ}(ha:a∉range L):
    ∃ k:ℂ ≃ₜ ℂ, (∀ t:ℝ,k (t:ℂ)=L t)∧k '' Hp=connectedComponentIn (range L)ᶜ a := by
  let W:=connectedComponentIn (range L)ᶜ a
  have hWo:IsOpen W:=hL.isClosed_range.isOpen_compl.connectedComponentIn
  have haW:a∈W:=mem_connectedComponentIn ha
  have hWconn:IsConnected W:=⟨⟨a,haW⟩,isPreconnected_connectedComponentIn⟩
  have hDis:Disjoint W (range L):=disjoint_left.2 fun z hz hzL=>(connectedComponentIn_subset _ _ hz) hzL
  have hCl:IsClosed (W∪range L):=CutTopology.isClosed_side hL.isClosed_range a
  exact half_plane hL hWo hWconn hDis hCl

theorem actual_ray_pair_side_half {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {A B:ℝ}{r a:ℂ}(hAB:A<B)(hB1:B<A+1)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (ha:a∉actualClosedParameterRay E A r∪actualClosedParameterRay E B r):
    ∃ k:ℂ ≃ₜ ℂ,k 0=r∧k '' Hp=connectedComponentIn
        (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ a:=by
  have hne:phaseAngle A≠phaseAngle B:=by
    intro he;obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 he
    have hj₁:(j:ℝ)<0:=by linarith
    have hj₂:(-1:ℝ)<j:=by linarith
    have h1:j<0:=by exact_mod_cast hj₁
    have h2:-1<j:=by exact_mod_cast hj₂
    omega
  let L:=pairPt E (phaseAngle A) (phaseAngle B) r
  have hL:IsClosedEmbedding L:=(pairPt_proper_embedding hd E (norm_phaseAngle A) (norm_phaseAngle B) hne hA hB).1
  have hRange:range L=actualClosedParameterRay E A r∪actualClosedParameterRay E B r:=by
    rw [show range L=range (pairPt E (phaseAngle A) (phaseAngle B) r) from rfl,pairPt_range,
      completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
  obtain ⟨k,hk,hSide⟩:=proper_line_side_half hL (by rwa [hRange])
  refine ⟨k,?_,by rwa [hRange] at hSide⟩
  simpa [L,pairPt_zero] using hk 0

end GeneralMultibrot.ActualWakeConnectedApproach
