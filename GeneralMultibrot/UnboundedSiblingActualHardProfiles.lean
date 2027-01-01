/- Actual terminal sibling estimates supply the complete §23 hard-ray
profile, including the original two parent rays and exterior connector. -/
module
public import GeneralMultibrot.UnboundedSiblingActualTerminalItems
public import GeneralMultibrot.ActualHardProfilesFromTerminal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (Sat Disks Entry InjDisks)
open ParamRays (Full Par Wk Lem2)
open ActualSibling19 (CenterSeed)
open ActualParamRayExterior ActualDynamicalBoettcher ParameterRaysCore
open ActualParamRayProfileBridge UnboundedHardBarrierProfiles UnboundedHardCopyAssembly
open UnboundedSiblingAnglesGeneral
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 2100000

theorem actual_complete_hard_profiles (E:ExteriorData Deg.d)
    (hEE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)(hC:0<C)
    {𝓒:Set (Sat C Λ)}{D:∀ Z∈𝓒,Disks Z}
    (hSeed:CenterSeed D)(hI:InjDisks 𝓒 D)(hEntry:Entry 𝓒)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)
    {θ RT C₀ C₂ C₁₇ C₈ C₁' C₂₄ B₀:ℝ}
    (hθ:0<θ)(hθ1:θ<1)(hRT:0<RT)(hC₀:0<C₀)(hC₂:1≤C₂)(hC₁₇:0≤C₁₇)(hC₈:1≤C₈)(hC₁':0<C₁')
    (hSmall:2*Real.pi/RT≤min (Real.exp Λ/4) (1/2)):
    ∃ p₀ k₀ N J₀:ℕ,∃ B K₀ K:ℝ,1≤B∧1≤K₀∧1≤K∧
      ∀ i:Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀,
        p₀ ≤ i.W.p → k₀ ≤ i.X.k → N ≤ i.W.q → K*i.X.U≤ i.W.q →
      ∀ size:ℝ,Lem2 i.X size C₂ C₀ RT →
      ∃ β:ℝ,∃ a:ℂ,Par i.X Φ i.W.th0 β∧Wk i.X Φ i.W.th0 β a∧
        (100:ℝ)≤ i.W.q ∧ J₀≤ i.W.q/2 ∧ RT≤ (i.W.q:ℝ)/2 ∧
        0≤K₀*i.X.U ∧ K₀*i.X.U≤ (i.W.q:ℝ)/100∧Real.logb (Deg.d:ℝ) B≤ (i.W.q:ℝ)/100∧
        RayProfiles i.X.n i.W.q J₀ E i.X.Y.ψ RT (K₀*i.X.U) C₀ B i.W.th0 β (i.W.ga i.W.q) := by
  obtain ⟨p₀,k₁,N,hTerm⟩:=actual_terminal_items hC hSeed hI hEntry hΦ hθ hθ1 hRT.le hC₀.le hC₁₇ hC₈ hC₁'
  obtain ⟨k₂,J₀,B,K₀,K,hB,hK₀,hK,hProf⟩:=ActualHardProfilesFromTerminal.actual_hard_rayProfiles hC hEntry hC₂ hC₀ hRT hSmall
  refine ⟨p₀,max k₁ k₂,N,J₀,B,K₀,K,hB,hK₀,hK,?_⟩
  intro i hp hk hq hKq size hL
  obtain ⟨Ψ,a,β,hPar',hWake'⟩:=i.W.wake
  obtain ⟨hPar,hWake⟩:=actual_same_external_pair E hEE hΦ hPar' hWake'
  obtain ⟨hlo,hgap,_⟩:=gam_bounds Deg.hd i.X.Y.n_pos i.W.AB i.W.width i.W.q2 (j:=i.W.q) (by have:=i.W.q2;omega) le_rfl
  have hD:0<(Deg.d:ℝ):=Nat.cast_pos.2 (by have:=Deg.hd;omega)
  have hGap:i.W.ga i.W.q-i.W.th0<(Deg.d:ℝ)^(-(i.X.n*(i.W.q-1):ℝ)):=by
    change gam Deg.d i.X.n i.W.A i.W.B i.W.q i.W.q-theta Deg.d i.X.n i.W.A<_
    refine hgap.trans_le (le_of_eq ?_)
    rw [Real.rpow_neg hD.le,←Real.rpow_natCast]
    congr 2
    push_cast [Nat.cast_sub (by have:=i.W.q2;omega : 1≤ i.W.q)]
    ring
  have hTerm':∀ s:ℝ,(i.W.q:ℝ)-4≤s→∃ T:ℂ,RT<‖T‖∧ParamRays.coord i.X.Y.ψ T=depthPoint i.X.n E (i.W.ga i.W.q) s∧
      ‖T-(i.W.q:ℂ)‖<(i.W.q:ℝ)^(1/4:ℝ):=by
    intro s hs
    obtain ⟨T,hT,hc,hb⟩:=hTerm i hp (le_of_max_le_left hk) hq s hs
    refine ⟨T,hT,?_,hb⟩
    rw [←actual_param_rayPt_eq_depthPoint hΦ E hEE]
    exact hc.symm
  have hRes:=hProf i.X i.hX (le_of_max_le_right hk) E hEE Φ i.W.th0 β a hPar hWake size hL C₀ i.W.q hKq
    (i.W.ga i.W.q) (sub_pos.1 hlo) hGap hTerm'
  exact ⟨β,a,hPar,hWake,hRes⟩

end GeneralMultibrot.ActualSibling21
