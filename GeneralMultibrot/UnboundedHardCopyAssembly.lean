/-
Private GeneralMultibrot research development.
Assembly of hard record-denominator copy contraction from the
actual source Ray/Green profiles. All geometric path lifting,
crosscut highest-hit, true multiplier clamping and connected
boundary bumping are proved; remaining dynamical profile inputs
are explicit.
-/
module
public import GeneralMultibrot.UnboundedHardBarrierProfiles

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedHardCopyAssembly
open UnboundedParameterChart UnboundedHardStripCrossing UnboundedHardBarrierCore UnboundedHardBarrierProfiles
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
set_option maxHeartbeats 1500000

/-- Remaining genuine dynamical estimates from source §§16--21.
The connector field has separately been proved from the actual
root-ray anchor and angular gap in UnboundedConnectorNearRoot. -/
structure RayProfiles {d : ℕ} (n q J₀ : ℕ) (E : ExteriorData d) (P : ℂ→ℂ)
    (A U H C θ₀ θ₁ γ : ℝ) : Prop where
  green : ∀ J : ℕ,J₀≤J→∀ v : ℂ,‖(J:ℂ)*v‖≤3*Real.pi/2 →
    greenPotential d (P (Complex.exp v)) 0≤C*(d:ℝ)^(-((J:ℝ)*(n:ℝ)))
  root₀ : ∀ s : ℝ,(q:ℝ)/3≤s→∃ z : ℂ,A≤‖z‖∧coord P z=depthPoint n E θ₀ s ∧ ‖z-(s:ℂ)‖≤U
  root₁ : ∀ s : ℝ,(q:ℝ)/3≤s→∃ z : ℂ,A≤‖z‖∧coord P z=depthPoint n E θ₁ s ∧ ‖z+(s:ℂ)‖≤s/2
  sibling : ∀ s : ℝ,(q:ℝ)-4≤s→∃ z : ℂ,A≤‖z‖∧coord P z=depthPoint n E γ s ∧ ‖z-(q:ℂ)‖≤(q:ℝ)/4
  connector : ∀ z₀ : ℂ,A≤‖z₀‖→coord P z₀=depthPoint n E θ₀ ((q:ℝ)-4) →
    ∀ θ∈Icc θ₀ γ,∃ z : ℂ,A≤‖z‖∧coord P z=depthPoint n E θ ((q:ℝ)-4) ∧ ‖z-z₀‖≤(q:ℝ)/4

/-- Actual sibling barrier from source profiles. -/
theorem actual_hard_barrier_of_source_profiles {d n q J₀ : ℕ}
    (hd : 2≤d) (hn : 0<n) (hq : (100:ℝ)≤(q:ℝ)) (hJ₀ : J₀≤q/2)
    (E : ExteriorData d) {P : ℂ→ℂ} {N : Set ℂ} (hN : N⊆multibrotSet d)
    {A U H C θ₀ θ₁ γ : ℝ} {center : ℂ}
    (hA : 0<A) (hAq : A≤(q:ℝ)/2) (hU : 0≤U) (hUq : U≤(q:ℝ)/100)
    (hH : 0≤H) (hC : 1≤C) (hCq : Real.logb (d:ℝ) C≤(q:ℝ)/100)
    (hθ : θ₀≤γ)
    (hland₀ : Tendsto (fun t=>parameterStrip E (t,θ₀)) (𝓝[>] 0) (𝓝 (P 1)))
    (hland₁ : Tendsto (fun t=>parameterStrip E (t,θ₁)) (𝓝[>] 0) (𝓝 (P 1)))
    (hlandS : Tendsto (fun t=>parameterStrip E (t,γ)) (𝓝[>] 0) (𝓝 (coord P (q:ℂ))))
    (hCont : ContinuousOn (coord P) {z : ℂ|A≤‖z‖})
    (hInj : InjOn (coord P) {z : ℂ|A≤‖z‖})
    (hNoRoot : ∀ z : ℂ,A≤‖z‖→coord P z≠P 1)
    (hStrip : ∀ z : ℂ,A≤‖z‖→coord P z∉multibrotSet d→0≤z.im ∧ z.im≤H)
    (hBottom : ∀ y∈Icc (-1:ℝ) 0,coord P ⟨q,y⟩∉N)
    (hWake : N⊆connectedComponentIn
      (actualClosedParameterRay E θ₀ (P 1)∪actualClosedParameterRay E θ₁ (P 1))ᶜ center)
    (hTop : ∀ x∈Icc ((q:ℝ)/2) (2*q),coord P ⟨x,H+1⟩∉connectedComponentIn
      (actualClosedParameterRay E θ₀ (P 1)∪actualClosedParameterRay E θ₁ (P 1))ᶜ center)
    (hProf : RayProfiles n q J₀ E P A U H C θ₀ θ₁ γ) :
    ∃ x : ℝ,JoinedIn
      {z∈Icc ((q:ℝ)/2) (2*q) ×ℂ Icc (-1) (H+1)|coord P z∉N}
      ⟨q,-1⟩ ⟨x,H+1⟩ := by
  let Rect := Icc ((q:ℝ)/2) (2*q) ×ℂ Icc (-1) (H+1)
  let G₀ := height d n ((q:ℝ)-4)
  let Glo := height d n ((q:ℝ)+(q:ℝ)/10)
  let Ghi := height d n ((q:ℝ)-(q:ℝ)/10)
  have hfar : Rect⊆{z : ℂ|A≤‖z‖} := fun z hz=>hAq.trans (hz.1.1.trans (Complex.re_le_norm _))
  obtain ⟨hG₀range,hRootProf,hCutProf⟩ := actual_root_ray_profile_reduction hd hn hq hJ₀ E hA hAq hU hUq
    hH hC hCq hInj hNoRoot hProf.green hStrip hProf.root₀ hProf.root₁
  have hSib : ∀ G∈Ioc (0:ℝ) G₀,∃ z∈Rect,coord P z=parameterStrip E (G,γ) := by
    intro G hG
    obtain ⟨s,hs⟩ := exists_depth hd hn hG.1
    have hDepth : (q:ℝ)-4≤s := (height_le_iff hd hn).1 (hs ▸ hG.2)
    obtain ⟨z,hz,he,hnz⟩ := hProf.sibling s hDepth
    have hRe := abs_le.1 ((Complex.abs_re_le_norm (z-(q:ℂ))).trans hnz)
    rw [Complex.sub_re,Complex.natCast_re] at hRe
    have hIm := hStrip z hz (by rw [he]; exact parameterStrip_outside E (height_pos hd s))
    exact ⟨z,⟨⟨by linarith [hRe.1],by linarith [hRe.2]⟩,by linarith [hIm.1],by linarith [hIm.2]⟩,
      by simpa [depthPoint,hs] using he⟩
  obtain ⟨T₀,hT₀,hAnchor,hTnear⟩ := hProf.root₀ ((q:ℝ)-4) (by linarith)
  have hTRe := abs_le.1 ((Complex.abs_re_le_norm _).trans hTnear)
  rw [Complex.sub_re,Complex.ofReal_re] at hTRe
  have hConnector : ∀ θ∈Icc θ₀ γ,∃ z∈Rect,coord P z=parameterStrip E (G₀,θ) := by
    intro θ ht
    obtain ⟨z,hz,he,hnz⟩ := hProf.connector T₀ hT₀ hAnchor θ ht
    have hRe := abs_le.1 ((Complex.abs_re_le_norm (z-T₀)).trans hnz)
    rw [Complex.sub_re] at hRe
    have hIm := hStrip z hz (by rw [he]; exact parameterStrip_outside E (height_pos hd _))
    exact ⟨z,⟨⟨by linarith [hRe.1,hTRe.1],by linarith [hRe.2,hTRe.2]⟩,
      by linarith [hIm.1],by linarith [hIm.2]⟩,he⟩
  exact actual_barrier_from_ray_profiles hd E hN (by positivity : 0<(q:ℝ)/2)
    (by nlinarith : (q:ℝ)/2≤2*q) (by constructor <;> linarith : (q:ℝ)∈Icc ((q:ℝ)/2) (2*q))
    hH hθ (height_pos hd _) (height_pos hd _) hG₀range hland₀ hland₁ hlandS
    (hCont.mono hfar) (hInj.mono hfar) hBottom hWake hTop hSib hConnector hRootProf hCutProf

/-- Final actual hard full-copy contraction, with explicitly
named genuine source profiles. The copy need only be compact and
connected, and no global analytic multiplier on it is assumed. -/
theorem actual_hard_copy_shrink_of_source_profiles {d n q J₀ : ℕ}
    (hd : 2≤d) (hn : 0<n) (hq : (100:ℝ)≤(q:ℝ)) (hJ₀ : J₀≤q/2)
    (E : ExteriorData d) {P : ℂ→ℂ} {N : Set ℂ} (hN : N⊆multibrotSet d)
    (hNcomp : IsCompact N) (hNconn : IsPreconnected N) (hNoRootN : P 1∉N)
    {A U H C θ₀ θ₁ γ : ℝ} {center : ℂ}
    (hA : 0<A) (hAq : A≤(q:ℝ)/2) (hU : 0≤U) (hUq : U≤(q:ℝ)/100)
    (hH : 0≤H) (hC : 1≤C) (hCq : Real.logb (d:ℝ) C≤(q:ℝ)/100) (hθ : θ₀≤γ)
    (hland₀ : Tendsto (fun t=>parameterStrip E (t,θ₀)) (𝓝[>] 0) (𝓝 (P 1)))
    (hland₁ : Tendsto (fun t=>parameterStrip E (t,θ₁)) (𝓝[>] 0) (𝓝 (P 1)))
    (hlandS : Tendsto (fun t=>parameterStrip E (t,γ)) (𝓝[>] 0) (𝓝 (coord P (q:ℂ))))
    (hCont : ContinuousOn (coord P) {z : ℂ|A≤‖z‖})
    (hInj : InjOn (coord P) {z : ℂ|A≤‖z‖})
    (hNoRoot : ∀ z : ℂ,A≤‖z‖→coord P z≠P 1)
    (hStrip : ∀ z : ℂ,A≤‖z‖→coord P z∉multibrotSet d→0≤z.im ∧ z.im≤H)
    (hBottom : ∀ y∈Icc (-1:ℝ) 0,coord P ⟨q,y⟩∉N)
    (hWake : N⊆connectedComponentIn
      (actualClosedParameterRay E θ₀ (P 1)∪actualClosedParameterRay E θ₁ (P 1))ᶜ center)
    (hTop : ∀ x∈Icc ((q:ℝ)/2) (2*q),coord P ⟨x,H+1⟩∉connectedComponentIn
      (actualClosedParameterRay E θ₀ (P 1)∪actualClosedParameterRay E θ₁ (P 1))ᶜ center)
    (hProf : RayProfiles n q J₀ E P A U H C θ₀ θ₁ γ)
    {R r ρ D : ℝ} (hR : 0<R) (hr : 0<r) (hrR : r<R)
    (hρ : 0<ρ) (hρr : ρ<r) (hρhalf : ρ≤1/2) (hD : 0≤D)
    (hP : DifferentiableOn ℂ P (ball (1:ℂ) R)) (hPInj : InjOn P (ball (1:ℂ) R))
    (hDer : ∀ w∈closedBall (1:ℂ) ρ,‖deriv P w‖≤D)
    (hρq : 12*Real.pi/(q:ℝ)<ρ) (hπq : 2*Real.pi≤(q:ℝ)/3)
    {ξ : ℂ} (hξ : ξ∈closedBall (1:ℂ) ρ) (hAttach : P ξ∈N)
    (hRight : 3*(q:ℝ)≤(T (Complex.log ξ)).re)
    (hLocalStrip : ∀ w∈closedBall (1:ℂ) ρ,P w∈N→0≤(T (Complex.log w)).im ∧ (T (Complex.log w)).im≤H) :
    N⊆P '' closedBall (1:ℂ) (12*Real.pi/(q:ℝ)) ∧
      ∀ x∈N,∀ y∈N,‖x-y‖≤24*Real.pi*D/(q:ℝ) := by
  obtain ⟨x,hPath⟩ := actual_hard_barrier_of_source_profiles hd hn hq hJ₀ E hN hA hAq hU hUq
    hH hC hCq hθ hland₀ hland₁ hlandS hCont hInj hNoRoot hStrip hBottom hWake hTop hProf
  let S := {z∈Icc ((q:ℝ)/2) (2*q) ×ℂ Icc (-1) (H+1)|coord P z∉N}
  have hS : ∀ z∈S,(q:ℝ)/3<z.re ∧ z.re<3*(q:ℝ) ∧ -1≤z.im ∧ z.im≤H+1 := by
    intro z hz
    exact ⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2],hz.1.2⟩
  have hAvoid : ∀ z∈S,P (Complex.exp (T z))∉N := fun z hz=>hz.2
  have hrEq : 4*Real.pi/((q:ℝ)/3)=12*Real.pi/(q:ℝ) := by ring
  obtain ⟨hSub,_,hDiam⟩ := whole_copy_shrink_from_hard_strip hNcomp hNconn hR hr hrR hρ hρr hρhalf hD
    hP hPInj hDer hNoRootN hξ hAttach hπq (by linarith : (q:ℝ)/3<3*(q:ℝ)) hH
    (hrEq.symm ▸ hρq) hRight hLocalStrip hS rfl rfl hPath hAvoid
  rw [hrEq] at hSub hDiam
  exact ⟨hSub,fun x hx y hy=>(hDiam x hx y hy).trans_eq (by ring)⟩

end GeneralMultibrot.UnboundedHardCopyAssembly
