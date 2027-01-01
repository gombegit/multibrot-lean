/- Private GeneralMultibrot research development.
The parameter ray profile theorems apply to the exact physical
exterior strips of the established five-piece barrier, with the
actual real visit law discharged. -/
module
public import GeneralMultibrot.ParamRayConnector
public import GeneralMultibrot.ActualParamRayProfileBridge
public import GeneralMultibrot.ActualRealVisitLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearRoot (Cyc)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Entry)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.ParamRays
open GeneralMultibrot.ActualParamRayProfileBridge
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.UnboundedHardBarrierProfiles
namespace GeneralMultibrot.ActualPhysicalCrossingProfiles
set_option maxHeartbeats 700000
set_option linter.concreteInstances false
variable [Deg : CuspDegree]

theorem actual_physical_crossing_fields {C Λ : ℝ} (hC:0<C) (hS:Schottky)
    {𝓒 : Set (Cyc.Sat C Λ)} (hE:Entry 𝓒) {C₂ C₀ RT : ℝ} (hC₂:1≤C₂) (hC₀:0<C₀) (hRT:0<RT) :
    ∃ k₀ : ℕ,∃ K₀:ℝ,1≤K₀ ∧ ∀ K,K₀≤K→∀ X : Full C Λ,X.sat∈𝓒→k₀≤X.k→
      ∀ E : ExteriorData Deg.d,(∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)→
      ∀ Φ : ℂ→ℂ,∀ ϑ₀ ϑ₁:ℝ,∀ a:ℂ,Par X Φ ϑ₀ ϑ₁→Wk X Φ ϑ₀ ϑ₁ a→
      (∀ s:ℝ,K*X.U≤s→∃ T:ℂ,RT<‖T‖ ∧
        UnboundedHardBarrierCore.coord X.Y.ψ T=depthPoint X.n E ϑ₀ s ∧ ‖T-s‖≤K*X.U) ∧
      (∀ s:ℝ,K*X.U≤s→∃ T:ℂ,RT<‖T‖ ∧
        UnboundedHardBarrierCore.coord X.Y.ψ T=depthPoint X.n E ϑ₁ s ∧ ‖T+s‖≤s/2) ∧
      ∀ s:ℝ,Lem2 X s C₂ C₀ RT→∀ q:ℕ,K*X.U≤q→∀ γ:ℝ,ϑ₀<γ→
        γ-ϑ₀<(Deg.d:ℝ)^(-(X.n*(q-1):ℝ))→
        ∃ T₀ : ℂ,RT<‖T₀‖ ∧
          UnboundedHardBarrierCore.coord X.Y.ψ T₀=depthPoint X.n E ϑ₀ (q-4) ∧
          ‖T₀-q‖≤K*X.U ∧ ∀ θ∈Icc ϑ₀ γ,∃ T:ℂ,RT<‖T‖ ∧
            UnboundedHardBarrierCore.coord X.Y.ψ T=depthPoint X.n E θ (q-4) ∧
            ‖T-T₀‖≤K*(Deg.d:ℝ)^(-(3*X.n:ℝ)) := by
  have hLaw : Visits.RealVisitLaw C Λ := ActualRealVisitLimit.actual_real_visit_law hC hS
  obtain ⟨k₀,K₀,hK,H⟩ := Full.crossing_fields hLaw hC hS hE hC₂ hC₀ hRT
  refine ⟨k₀,K₀,hK,?_⟩
  intro K hK' X hX hk E hEE Φ ϑ₀ ϑ₁ a P W
  obtain ⟨h0,h1,h2⟩ := H K hK' X hX hk Φ ϑ₀ ϑ₁ a P W
  have hEq (θ s:ℝ) : ParamRays.rayPt Φ X.n θ s=depthPoint X.n E θ s :=
    actual_param_rayPt_eq_depthPoint P.ext E hEE X.n θ s
  refine ⟨?_,?_,?_⟩
  · intro s hs
    obtain ⟨T,hT,he,hb⟩ := h0 s hs
    exact ⟨T,hT,he.trans (hEq ϑ₀ s),hb⟩
  · intro s hs
    obtain ⟨T,hT,he,hb⟩ := h1 s hs
    exact ⟨T,hT,he.trans (hEq ϑ₁ s),hb⟩
  · intro s L q hq γ hγ hgap
    obtain ⟨T₀,hT₀,he₀,hb₀,Hθ⟩ := h2 s L q hq γ hγ hgap
    refine ⟨T₀,hT₀,he₀.trans (hEq ϑ₀ (q-4)),hb₀,?_⟩
    intro θ hθ
    obtain ⟨T,hT,he,hb⟩ := Hθ θ hθ
    exact ⟨T,hT,he.trans (hEq θ (q-4)),hb⟩

/-- The true Green bound supplying the vertical-cut depth estimate. -/
theorem actual_physical_green_profile {C Λ : ℝ} (hC:0<C) (hS:Schottky) :
    ∃ k₀ J₀:ℕ,∃ B:ℝ,1≤B ∧ ∀ Z:Visits.Sat C Λ,k₀≤Z.k→∀ J:ℕ,J₀≤J→∀ v:ℂ,
      ‖(J:ℂ)*v‖≤3*Real.pi/2 → greenPotential Deg.d (Z.ψ (exp v)) 0≤B*(Deg.d:ℝ)^(-((J:ℝ)*(Z.n:ℝ))) := by
  have hLaw : Visits.RealVisitLaw C Λ := ActualRealVisitLimit.actual_real_visit_law hC hS
  obtain ⟨k₀,J₀,B,H⟩ := Visits.lemma_16_4 (hReal:=hLaw) hC hS (ε:=Real.pi/2)
    (by positivity) (by linarith [Real.pi_pos])
  refine ⟨k₀,J₀,max 1 B,le_max_left _ _,?_⟩
  intro Z hk J hJ v hv
  have hh : ‖J*v‖≤2*Real.pi-Real.pi/2 := by linarith
  have h := (H Z hk J hJ v hh).2 (greenPotential Deg.d (Z.ψ (exp v)) 0) rfl
  refine h.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

end GeneralMultibrot.ActualPhysicalCrossingProfiles
