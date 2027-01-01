/- The same composite used in the actual paired normalized
cap-class transport is a genuine global analytic QC map.
Its chosen two homeomorphisms are not replaced by new charts. -/
module
public import GeneralMultibrot.RigidityLocalQC
@[expose] public section
noncomputable section
open Function
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1000000

theorem actual_normalized_comparison_QC (Ja Jb Q:ℂ≃ₜℂ)
    {ba bb b:NoWanderingDomains.BeltramiCoeff}
    (ha:NoWanderingDomains.IsQCAnalytic Ja ba)(hb:NoWanderingDomains.IsQCAnalytic Jb bb)
    (hQ:NoWanderingDomains.IsQCAnalytic Q b):
    ∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (Jb∘Q∘Ja.symm) β:=by
  let J:=ha.1.1.homeomorph (Ja:ℂ→ℂ)
  have hJ:J=Ja:=by ext z;rfl
  obtain ⟨βI,hI⟩:=ha.inverse_isQCAnalytic
  have hI':NoWanderingDomains.IsQCAnalytic J.symm βI:=hI
  rw[hJ] at hI'
  obtain ⟨β₀,h₀⟩:=qc_comp hQ hI'
  exact qc_comp hb h₀

end GeneralMultibrot.ActualNormalizedFilledEnd
