/- Fully concrete physical ordinary-cap loop bridge: actual common analytic multiplier chart and anchored periodic Z with L41 prefix, actual center disks/loop and exact same-pair CenterCurve, and actual captured boundary profiles. All abstract Branch, near-mark, closest-label, inverse-mark, terminal noncut, puncture and motion-length obligations are derived here. -/
module
public import GeneralMultibrot.ActualContainOrdinaryLoop
public import GeneralMultibrot.ActualContainUnitCapLabels
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.ActualContainRadialSteps
open GeneralMultibrot.UnboundedActualMotionBoundaryLabels
open GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.UnboundedActualCenterCurveLabel
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.UnboundedPLYExterior GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedPLYEnclosingLoop
open GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCuspTheory
set_option maxHeartbeats 3800000

/-- Exact ordinary degree-general physical loop from the true
center cap and actual analytic moving/capture inputs. The fixed
constants ρ,A do not depend on n,l,N, the center or the parameter. -/
theorem actual_concrete_ordinary_loop_budget {S B₀ a₀:ℝ}(hS:1 ≤ S)(hB:0 ≤ B₀)(ha₀:0 < a₀)(k:ℕ):
    ∃ρ E:ℝ,0 < ρ∧ρ ≤ 1/2∧0 < E∧
    ∀{d n l N:ℕ}(hd:2 ≤ d)(hn:1 < n)(hN:2*n ≤ N)(hNl:(l+1)*n ≤ N)
    {x ε:ℝ}(hx:1 ≤ x)(hε:0 < ε)(hε1:ε ≤ 1)(hεmin:a₀/x^k ≤ ε)
    {ζ:ℂ}(hζ:‖ζ‖=1){t:ℂ}(ht:‖t‖ ≤ 1/2)
    {c₀:ℂ}(hC:IsCenter d c₀ n)(A:HyperbolicMultiplierChart d n c₀)(hCenter:A.center=c₀)
    {c Z α:ℂ → ℂ}(hc:AnalyticOnNhd ℂ c (ball (0:ℂ) 1∪ball ζ ε))
    (hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball ζ ε))(hZ0:Z 0=0)(hEq:EqOn c A.ψ (ball (0:ℂ) 1))
    (hPer:∀μ∈ball (0:ℂ) 1∪ball ζ ε,ExactPeriodicPoint d (c μ) (Z μ) n∧cycleMultiplier d (c μ) (Z μ) n=μ^(d-1))
    (hPrefix:∀μ∈ball (0:ℂ) 1∪ball ζ ε,μ≠0 → InjOn (fun j:ℕ=>criticalOrbit d (c μ) j) (Iic N))
    {a b:ℝ}(hab:a < b)(hcμ:c (last ζ ε t)∈multibrotSet d)
    {U A₀:Set ℂ}(hUo:IsOpen U)(hUb:Bornology.IsBounded U)(hUc:IsConnected U)
    {J:ℝ → ℂ}{T:Set ℝ}(C:CenterCurve hd c₀ (l*n) a b (α 0) U J T)
    (hα0:(criticalIter d c₀)^[n] (α 0)=α 0)
    (hD1:closedBall (orbitPoint d c₀ 0 1) (spacing (centerMarks d c₀) (orbitPoint d c₀ 0 1)/(16*S))⊆U)
    (hD:∀i:Fin n,i.val≠1 → closedBall (orbitPoint d c₀ 0 i.val) (spacing (centerMarks d c₀) (orbitPoint d c₀ 0 i.val)/(16*S))⊆A₀)
    (hY:IsOpen (closure U∪A₀)ᶜ)
    {γ:ℝ → ℂ}(hγ:Enclosing (closure U) A₀ γ)(hSmooth:PwSmooth γ)
    (hLen:len (closure U∪A₀)ᶜ γ ≤ ENNReal.ofReal (Real.exp (B₀*Real.sqrt x)))
    {Y:Bool → ℝ → ℂ → ℂ}
    (Bdry₀:Boundary d ((l+1)*n) (ball (0:ℂ) 1) c
       (Lab.val (roofProfile hd c a b) (fun σ τ ν=>dynamicalDepthPoint d hd (c ν) (pairAngle a b σ) τ) α)
       (fun i:Fin n=>fun μ=>orbitPoint d (c μ) (orbitPoint d (c μ) (Z μ) 1) i.val))
    (Bdry₁:Boundary d ((l+1)*n) (last ζ ε '' ball (0:ℂ) 1) c (Lab.val (roofProfile hd c a b) Y α)
       (fun i:Fin n=>fun μ=>orbitPoint d (c μ) (orbitPoint d (c μ) (Z μ) 1) i.val))
    (hMatch:∀σ:Bool,∀τ:ℝ,0 < τ → Y σ τ (last ζ ε 0)=dynamicalDepthPoint d hd (c (last ζ ε 0)) (pairAngle a b σ) τ)
    (L:LittleReturn d (c (last ζ ε t)) n)
    (hU:L.U=connectedComponentIn (((criticalIter d (c (last ζ ε t)))^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ,0 < i → i < n → (criticalIter d (c (last ζ ε t)))^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    (hα:α (last ζ ε t)∈criticalIter d (c (last ζ ε t)) '' littleFill L)
    (hαF:(criticalIter d (c (last ζ ε t)))^[n] (α (last ζ ε t))=α (last ζ ε t))
    (hYc:∀σ,ContinuousOn (fun u=>Y σ u (last ζ ε t)) (Ioi 0))
    (hYG:∀σ u,0 < u → greenPotential d (c (last ζ ε t)) (Y σ u (last ζ ε t))=(d:ℝ)^(-u))
    (hYb:∀σ u,0 < u → (criticalIter d (c (last ζ ε t)))^[n] (Y σ (u+n) (last ζ ε t))=Y σ u (last ζ ε t))
    (hYl:∀σ,Tendsto (fun u=>Y σ u (last ζ ε t)) atTop (𝓝 (α (last ζ ε t))))
    (hAP:(phaseAngle a)^(d^n)=phaseAngle a)
    (hYInit:∀u:ℝ,0 < u → u ≤ n → Y false u (last ζ ε t)=dynamicalDepthPoint d hd (c (last ζ ε t)) a u),
    let K:=criticalIter d (c (last ζ ε t)) '' littleFill L
    ∃φ Θ:ℂ → ℂ,Ext K φ Θ∧∃β:ℝ → ℂ,PwSmooth β∧
      MarkedLoop (K∪otherCriticalValues d (c (last ζ ε t)) n)ᶜ φ β∧
      len (K∪otherCriticalValues d (c (last ζ ε t)) n)ᶜ β ≤ ENNReal.ofReal (Real.exp (E*Real.sqrt x)):=by
  obtain ⟨ρ,E,hρ,hρ1,hE,hLoop⟩:=actual_ordinary_radial_loop_budget hS hB ha₀ k
  refine ⟨ρ,E,hρ,hρ1,hE,?_⟩
  intro d n l N hd hn hN hNl x ε hx hε hε1 hεmin ζ hζ t ht c₀ hC A hCenter c Z α hc hZ hZ0 hEq hPer hPrefix
    a b hab hcμ U A₀ hUo hUb hUc J T C hα0 hD1 hD hY γ hγ hSmooth hLen Y Bdry₀ Bdry₁ hMatch L hU hVc hVb hVf hSkip h0 hα hαF hYc hYG hYb hYl hAP hYInit
  dsimp only
  have hn0:0 < n:=by omega
  have hc0:c 0=c₀:=by rw [hEq (mem_ball_self one_pos),A.ψ_zero,hCenter]
  let w:Fin n → ℂ → ℂ:=fun i μ=>orbitPoint d (c μ) (orbitPoint d (c μ) (Z μ) 1) i.val
  let mark:ℕ → Fin n:=fun i=>⟨(i-1)%n,Nat.mod_lt _ hn0⟩
  have hw0:∀i,w i 0=orbitPoint d c₀ (orbitPoint d c₀ 0 1) i.val:=by intro i;dsimp [w];rw [hc0,hZ0];rfl
  obtain ⟨near,hnear,hDisk1,hDiskOther⟩:=actual_center_disk_label_inputs hC hn hS hD1 hD
  have hDisk1':closedBall (w (mark 1) 0) (‖w (near 1) 0-w (mark 1) 0‖/(16*S))⊆U:=by
    simp only [hw0];exact hDisk1
  have hDiskOther':∀i:ℕ,2 ≤ i → i ≤ n → closedBall (w (mark i) 0) (‖w (near i) 0-w (mark i) 0‖/(16*S))⊆A₀:=by
    intro i hi hin;simp only [hw0];exact hDiskOther i hi hin
  let s₀:ℂ:=(ρ:ℂ)*ζ
  have hsb:s₀∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,show s₀=(ρ:ℂ)*ζ from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ.le,hζ,mul_one];linarith
  have hNear:∀i:ℕ,0 < i → i ≤ n → ‖criticalOrbit d (c s₀) i-w (mark i) s₀‖ ≤
      4*‖s₀‖/(1-‖s₀‖)^2*‖w (near i) s₀-w (mark i) s₀‖:=by
    intro i hi hin
    have hne:(near i).val≠(i-1)%n:=fun he=>hnear i (Fin.ext he)
    exact actual_unit_cap_shifted_near hd A hEq hZ hZ0 hPer hsb hi (near i).isLt hne
  obtain ⟨B₁,B₂⟩:=actual_unit_cap_shifted_branches hn0 hN hζ hε hε1 hc hZ (fun μ hm=>(hPer μ hm).1) hPrefix
  let μ:=last ζ ε t
  have htb:t∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (ht.trans_lt (by norm_num))
  have hμ:=last_domain hζ hε hε1 htb
  have hαZ:=actual_vertex_avoids_prefix hn0 hNl ⟨hn0,hαF⟩ (hPrefix μ (Or.inr hμ.1) hμ.2)
  have C':CenterCurve hd (c 0) (l*n) a b (α 0) U J T:=hc0.symm ▸ C
  exact hLoop hd hn0 hx hε hε1 hεmin hζ ht hab (hc0.symm ▸ hC.mem_multibrotSet) hcμ hUo hUb hUc C'
    (hc0.symm ▸ hα0) mark near hNear hDisk1' hDiskOther' hY hγ hSmooth hLen B₁ B₂ Bdry₀ Bdry₁ hMatch L hU hVc hVb hVf hSkip h0 hα hαZ hYc hYG hYb hYl hAP hYInit

end GeneralMultibrot.ActualContain
