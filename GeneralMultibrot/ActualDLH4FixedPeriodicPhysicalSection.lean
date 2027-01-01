/- The real common physical beta inverse section does not
need a global marked cut-cell inverse assumption. The actual
absolute beta divider is periodic and hence cannot be any
actual critical orbit value. A local ball in the exact global
regular-value covering has a unique inverse branch fixing it. -/
module
public import GeneralMultibrot.ActualFineStarCoverSheets
public import GeneralMultibrot.ActualDLReferenceLocalSectionNeighborhood
public import GeneralMultibrot.RepellingLandingMotion
public import GeneralMultibrot.PolynomialCovering
@[expose] public section
open Set Function Filter Topology Complex Metric
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualFineStarCoverSheets
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 3200000

theorem actual_H4_fixed_period_physical_section {d t:ℕ}(hd:2≤d){c z:ℂ}
    (hc:c∈RepellingInfinite d)(ht:0<t)(hFix:((criticalIter d c)^[t]) z=z):
    let F:ℂ→ℂ:=(criticalIter d c)^[t]
    let Y:=(criticalValueSet d c t)ᶜ
    let X:=F⁻¹'Y
    let hFM:MapsTo F X Y:=fun _ hz=>hz
    IsOpen X∧IsOpen Y∧IsCoveringMap hFM.restrict∧
      ∃Z:Set ℂ,IsOpen Z∧Z⊆Y∧IsPreconnected Z∧z∈Z∧
        ∃g:ℂ→ℂ,ContinuousOn g Z∧MapsTo g Z X∧
          (∀w∈Z,F (g w)=w)∧g z=z:=by
  dsimp only
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let Y:=(criticalValueSet d c t)ᶜ
  let X:=F⁻¹'Y
  have hNo:∀i:ℕ,criticalOrbit d c i≠z:=
    critical_orbit_cannot_meet_preperiodic hc (m:=0) ht (by rw [orbitPoint_zero];exact hFix)
  have hzY:z∈Y:=by rintro ⟨i,hi,he⟩;exact hNo i he
  have hFin:(criticalValueSet d c t).Finite:=(finite_Icc 1 t).image _
  have hYo:IsOpen Y:=hFin.isClosed.isOpen_compl
  have hXo:IsOpen X:=hYo.preimage (return_continuous d c t)
  let FM:MapsTo F X Y:=fun _ hz=>hz
  have hCov:IsCoveringMap FM.restrict:=(iterate_isCoveringMapOn hd c t).isCoveringMap_restrictPreimage
  obtain ⟨r,hr,hZ⟩:=Metric.mem_nhds_iff.1 (hYo.mem_nhds hzY)
  let Z:=ball z r
  have hzZ:z∈Z:=mem_ball_self hr
  obtain ⟨g,hgd,hFg,hgz⟩:=inverse_on_ball hd c t hr hFix hZ
  have hgm:MapsTo g Z X:=by
    intro x hx
    change F (g x)∈Y
    rw [show F (g x)=x from hFg x hx]
    exact hZ hx
  exact ⟨hXo,hYo,hCov,Z,isOpen_ball,hZ,(convex_ball _ _).isPreconnected,hzZ,
    g,hgd.continuousOn,hgm,hFg,hgz⟩

end GeneralMultibrot.ActualDLRealAttachment
