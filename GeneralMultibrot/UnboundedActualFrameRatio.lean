/-
Private GeneralMultibrot research development.
Actual §6 frame geometry supplies the complete center ratio Prop.15.2.
-/
module
public import GeneralMultibrot.UnboundedActualCenterFrame
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualFrameRatio
open UnboundedActualCenterFrame UnboundedCenterRatioDataBridge
open UnboundedCuspTheory (CuspDegree)
open ElementarySchottkyConsequences
variable [Deg : CuspDegree]
set_option maxHeartbeats 1500000

theorem actual_frame_center_ratio {C : ℝ} (hC : 1≤C) :
    ∃ C₀ : ℝ,0<C₀ ∧ ∀ (F : Frame C) (h : ℕ),(h:ℤ)=F.h→
      ∀ i j,¬ (F.n:ℤ)∣j-i → ‖F.w (i+h)-F.w i‖≤C₀*‖F.w j-F.w i‖ := by
  obtain ⟨C',hCC,hData⟩ := data_of_frame hC
  obtain ⟨C'',hC'',hRatioData⟩ := center_ratio_data_of (hC.trans hCC)
  obtain ⟨C₀,hC₀,hR⟩ := UnboundedCenterRatio.lemma_15_2 schottky hC''
  refine ⟨C₀,hC₀,fun F h hh i j hij=>?_⟩
  obtain ⟨D,A,hk,hnm,hν,hν',hI,hη,hy,hτ,hx,hℓ⟩ := hData F
  have hn : D.n=F.n := by simp only [UnboundedCenterGeometry.Data.n,Frame.n,hk,hnm]
  have hH : (h:ℤ)=D.h := by rw [hh];simp only [UnboundedCenterGeometry.Data.h,Frame.h,hν',hnm]
  obtain ⟨E,heK,heN,heH,heX⟩ := hRatioData D A h hH
  have hEN : E.n=F.n := heN.trans hn
  let B : UnboundedCenterRatio.Basins E :=
    { w:=F.w,p:=F.P,B:=F.F
      w_ne:=fun i j hij=>F.w_ne i j (by change ¬ (F.n:ℤ)∣j-i; rwa [←hEN])
      p_diff:=fun i=>(F.P_univ i).diff
      p_ne:=fun i j z hz he=>((F.P_univ i).maps (mem_ball_zero_iff.2 hz))
        (he.symm ▸ F.w_mem j)
      p_h:=fun i=>by rw [heH,hh];simpa using F.P_h i 1
      B_diff:=F.F_diff,B_inj:=F.F_inj,B_zero:=F.F_zero
      B_ne:=fun i j z hz=>F.F_ne i j z (mem_ball_zero_iff.2 hz)
      p_x:=fun i=>by rw [heX,hx];exact F.x_phys i }
  have hres := hR E B i j (by rwa [hEN])
  simpa [B,heH] using hres

end GeneralMultibrot.UnboundedActualFrameRatio
