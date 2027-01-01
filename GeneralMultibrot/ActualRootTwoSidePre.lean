/- The two physical sides use different true periods and actual
parameter heights. They share the one genuine root start and log limit. -/
module
public import GeneralMultibrot.ActualRootPreAdapter
public import GeneralMultibrot.ActualRootTwoArmGlue
public import GeneralMultibrot.SatelliteActualSingleReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteStageCMarkControls GeneralMultibrot.SatelliteMovingNormalizedReturn
open GeneralMultibrot.SatelliteActualPairPathModels GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.SatelliteActualSingleReturn
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2500000

def negativeWidth (d k:ℕ):ℝ:=1/(10000*(d:ℝ)^3*(k:ℝ)^2)
lemma negativeWidth_props {d k:ℕ}(hd:2≤d)(hk:2≤k):
    0<negativeWidth d k ∧ negativeWidth d k≤1/3 ∧ negativeWidth d k*(d:ℝ)^3*(k:ℝ)^2≤1/10000:=by
  have hD:2≤(d:ℝ):=by exact_mod_cast hd
  have hK:2≤(k:ℝ):=by exact_mod_cast hk
  have hd0:0<(d:ℝ):=by linarith
  have hk0:0<(k:ℝ):=by linarith
  unfold negativeWidth
  refine ⟨by positivity,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).2
    have hD1:1≤(d:ℝ)^3:=one_le_pow₀ (by linarith)
    have hK1:1≤(k:ℝ)^2:=one_le_pow₀ (by linarith)
    nlinarith [one_le_mul_of_one_le_of_one_le hD1 hK1]
  · have h:(1/(10000*(d:ℝ)^3*(k:ℝ)^2))*(d:ℝ)^3*(k:ℝ)^2=1/10000:=by field_simp
    rw [h]

theorem actual_positive_physical_pre {d n:ℕ}(hd:2≤d){cc:ℂ}
    (hcc:cc∈attractingPeriodLocus d n)(Ac:HyperbolicMultiplierChart d n cc)
    {c μ:ℝ→ℂ}(hcμ:∀ q∈Ioc (0:ℝ) (1/3),μ q∈ball (0:ℂ) 1∧c q=Ac.ψ (μ q))
    {Φ Ψ:ℝ→ℂ→ℂ}
    (hChart:∀ q∈Ioc (0:ℝ) (1/3),JordanChart (Ψ q)∧EqOn (Ψ q) (Φ q∘toHalfPlane (radius q)) (ball 0 1))
    (hΨC:ContinuousOn (fun p:ℝ × ℂ=>Ψ p.1 p.2) (Ioc 0 (1/3)×ˢclosedBall 0 1))
    (hΦC:ContinuousOn (fun p:ℝ × ℂ=>Φ p.1 p.2) (Icc 0 (1/3)×ˢHp))
    (hModel:∀ q∈Ioc (0:ℝ) (1/3),Conf (Φ q) (fatouComponent d (c q) 0)∧Φ q I=0∧
      ∀ z∈Hp,(criticalIter d (c q))^[n] (Φ q z)=Φ q (normalizedReturn d 1 (radius q) z))
    (h0:(0:ℂ)∈interior (filledJuliaSet d (c 0)))
    (hRootAvoid:∀ v∈Hp,v≠I→Φ 0 v∉criticalPrefixSet d (c 0) n)
    (hStart0:Φ 0 (cinv (rootW d 0))=orbitPoint d (c 0) 0 n)
    {u x:ℝ→ℂ} (hu:∀ q∈Ioc (0:ℝ) (1/3),‖u q‖=1∧x q=Ψ q (u q)∧chi q (u q)≠1)
    {R:ℝ→ℝ→ℂ}(hRC:ContinuousOn (fun p:ℝ × ℝ=>R p.1 p.2) (Icc 0 (1/3)×ˢIcc 0 1))
    {uRay:ℂ}(hRay:‖uRay‖=1)
    (hCM:∀ q∈Icc (0:ℝ) (1/3),c q∈multibrotSet d)
    {h:ℝ}(hh:0<h)
    (hR:∀ q∈Icc (0:ℝ) (1/3),x q∈frontier (fatouComponent d (c q) 0)∧R q 0=x q∧
      ∀ t>0,R q t=rayPt (fun p=>globalChi d hd p.1 p.2) (c q) uRay (h*t)) :
    Pre R (fun q=>orbitPoint d (c q) 0 n) (fun q=>criticalPrefixSet d (c q) n)
      (1/3) 1 (δd d) Ψ (Φ 0) (rootW d) (fun _=>1) u x:=by
  -- Positive-side first return has only the initial critical puncture.
  have hδ:0<δd d:=by unfold δd;positivity
  have hδ1:δd d≤1:=by unfold δd;apply (div_le_one (by positivity)).2;linarith [show 0≤(d:ℝ) by positivity]
  -- The abstract adapter accepts the actual exterior ray at positive
  -- physical height; use its ray-avoidance version with scaled height.
  simpa only [one_mul] using (actual_root_pre_adapter_scaled (k:=1) hd (by omega) hcc Ac (by norm_num) (by norm_num) one_pos hδ hδ1
    hcμ norm_one hChart hΨC hΦC hModel h0 (by simpa using hRootAvoid) (rootW_cont d)
    (fun q hq=>let H:=rootW_bounds hd hq.1 hq.2;⟨hδ.trans_le H.1,H.2⟩)
    (fun q hq=>rootW_eq_actual_positive hd hq.1 hq.2) (by simpa using hStart0)
    (fun q hq j hj=>Or.inl (by
      have he:j=0:=by omega
      rw [he]
      exact stageChi_initial hq.1 _ _))
    continuousOn_const (fun _ _=>norm_one) (fun q hq=>by simp;exact hq.1.le) hu hRC hRay hCM hh hR)

theorem actual_negative_physical_pre {d n k:ℕ}(hd:2≤d)(hk:2≤k){cp:ℂ}
    (hcp:cp∈attractingPeriodLocus d n)(Ap:HyperbolicMultiplierChart d n cp)
    {c μ:ℝ→ℂ}(hcμ:∀ q∈Ioc 0 (negativeWidth d k),μ q∈ball (0:ℂ) 1∧c q=Ap.ψ (μ q))
    {ξ:ℂ}(hξ:IsPrimitiveRoot ξ k){Φ Ψ:ℝ→ℂ→ℂ}
    (hChart:∀ q∈Ioc 0 (negativeWidth d k),JordanChart (Ψ q)∧EqOn (Ψ q) (Φ q∘toHalfPlane (radius q)) (ball 0 1))
    (hΨC:ContinuousOn (fun p:ℝ × ℂ=>Ψ p.1 p.2) (Ioc 0 (negativeWidth d k)×ˢclosedBall 0 1))
    (hΦC:ContinuousOn (fun p:ℝ × ℂ=>Φ p.1 p.2) (Icc 0 (negativeWidth d k)×ˢHp))
    (hModel:∀ q∈Ioc 0 (negativeWidth d k),Conf (Φ q) (fatouComponent d (c q) 0)∧Φ q I=0∧
      ∀ z∈Hp,(criticalIter d (c q))^[n] (Φ q z)=Φ q (normalizedReturn d ξ (radius q) z))
    (h0:(0:ℂ)∈interior (filledJuliaSet d (c 0)))
    (hRootAvoid:∀ v∈Hp,v≠I→Φ 0 v∉criticalPrefixSet d (c 0) (k*n))
    (hStart0:Φ 0 (cinv (rootW d 0))=orbitPoint d (c 0) 0 (k*n))
    {e u x:ℝ→ℂ}
    (heC:ContinuousOn e (Ioc 0 (negativeWidth d k)))
    (heN:∀ q∈Ioc 0 (negativeWidth d k),‖e q‖=1)
    (heB:∀ q∈Ioc 0 (negativeWidth d k),‖e q-1‖≤2*(d:ℝ)*(k:ℝ)*q∧‖e q-1‖≤1/50)
    (hu:∀ q∈Ioc 0 (negativeWidth d k),‖u q‖=1∧x q=Ψ q (u q)∧chi q (u q)≠e q)
    {R:ℝ→ℝ→ℂ}(hRC:ContinuousOn (fun p:ℝ × ℝ=>R p.1 p.2) (Icc 0 (negativeWidth d k)×ˢIcc 0 1))
    {uRay:ℂ}(hRay:‖uRay‖=1)
    (hCM:∀ q∈Icc 0 (negativeWidth d k),c q∈multibrotSet d)
    {h:ℝ}(hh:0<h)
    (hR:∀ q∈Icc 0 (negativeWidth d k),x q∈frontier (fatouComponent d (c q) 0)∧R q 0=x q∧
      ∀ t>0,R q t=rayPt (fun p=>globalChi d hd p.1 p.2) (c q) uRay (h*t)) :
    Pre R (fun q=>orbitPoint d (c q) 0 (k*n)) (fun q=>criticalPrefixSet d (c q) (k*n))
      (negativeWidth d k) (2*(d:ℝ)*(k:ℝ)) (δd d) Ψ (Φ 0) (parentRootW d k ξ) e u x:=by
  obtain ⟨hq₀,hq₃,hs⟩:=negativeWidth_props hd hk
  obtain ⟨hWc,hW0,hW,hPrior⟩:=parentRootW_controls hd hk hξ hq₀ hq₃ hs
  have hδ:0<δd d:=by unfold δd;positivity
  have hδ1:δd d≤1:=by unfold δd;apply (div_le_one (by positivity)).2;linarith [show 0≤(d:ℝ) by positivity]
  have hD:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hK:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  refine actual_root_pre_adapter_scaled hd (by omega) hcp Ap hq₀ (by linarith) (by positivity) hδ hδ1
    hcμ (hξ.norm'_eq_one (by omega)) hChart hΨC hΦC hModel h0 hRootAvoid hWc
    (fun q hq=>⟨hδ.trans_le (hW q hq).1,(hW q hq).2⟩)
    (fun q hq=>if_neg (not_le.2 hq.1)) (by rwa [hW0]) ?_ heC heN heB hu hRC hRay hCM hh hR
  intro q hq j hj
  rcases hPrior q hq j hj with h|h
  · exact Or.inl h
  · exact Or.inr ⟨h.1.trans (by nlinarith [mul_nonneg (show 0≤(d:ℝ)-1 by linarith) (show 0≤2*(k:ℝ)*q by exact mul_nonneg (by positivity) hq.1.le)]),h.2⟩

end GeneralMultibrot.ActualMotionQuasisymmetry
