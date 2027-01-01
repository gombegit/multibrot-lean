/- Private GeneralMultibrot research development.
Localize the genuine parameter ray and equipotential profiles in the
physical rectangle required by the established sibling barrier. -/
module
public import GeneralMultibrot.ActualPhysicalCrossingProfiles
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearRoot (Cyc)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Entry)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.ParamRays (Full Par Wk Lem2)
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.UnboundedHardBarrierProfiles
open GeneralMultibrot.UnboundedHardBarrierCore (coord parameterStrip_outside)
open GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualPhysicalCrossingProfiles
namespace GeneralMultibrot.ActualRootCrossingRectangle
set_option maxHeartbeats 1250000
set_option linter.concreteInstances false
variable [Deg : CuspDegree]

theorem actual_root_crossing_rectangle_profiles {C Λ:ℝ} (hC:0<C) (hS:Schottky)
    {𝓒:Set (Cyc.Sat C Λ)} (hE:Entry 𝓒)
    {C₂ C₀ A:ℝ} (hC₂:1≤C₂) (hC₀:0<C₀) (hA:0<A)
    (hSmall:2*Real.pi/A≤min (Real.exp Λ/4) (1/2)) :
    ∃ k₀:ℕ,∃ K:ℝ,1≤K ∧ ∀ X:Full C Λ,X.sat∈𝓒→k₀≤X.k→
      ∀ E:ExteriorData Deg.d,(∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)→
      ∀ Φ:ℂ→ℂ,∀ θ₀ θ₁:ℝ,∀ a:ℂ,Par X Φ θ₀ θ₁→Wk X Φ θ₀ θ₁ a→
      ∀ size:ℝ,Lem2 X size C₂ C₀ A→∀ H:ℝ,0≤H→
      (∀ T:ℂ,A≤‖T‖→coord X.Y.ψ T∉multibrotSet Deg.d→0≤T.im ∧ T.im≤H)→
      ∀ q:ℕ,K*X.U≤q→∀ γ:ℝ,θ₀<γ→γ-θ₀<(Deg.d:ℝ)^(-(X.n*(q-1):ℝ))→
      let Rect := Icc ((q:ℝ)/2) (2*q) ×ℂ Icc (-1) (H+1)
      let G₀ := height Deg.d X.n ((q:ℝ)-4)
      let Glo := height Deg.d X.n ((q:ℝ)+(q:ℝ)/10)
      let Ghi := height Deg.d X.n ((q:ℝ)-(q:ℝ)/10)
      G₀∈Icc Glo Ghi ∧
      (∀ θ∈Icc θ₀ γ,∃ T∈Rect,coord X.Y.ψ T=parameterStrip E (G₀,θ)) ∧
      (∀ G∈Icc Glo Ghi,∃ z∈Rect,coord X.Y.ψ z=parameterStrip E (G,θ₀)) ∧
      (∀ z₀∈Rect,coord X.Y.ψ z₀=parameterStrip E (G₀,θ₀) →
        ∀ y∈Icc (-1:ℝ) (H+1),
        coord X.Y.ψ ⟨z₀.re,y⟩∈actualClosedParameterRay E θ₀ (X.Y.ψ 1)∪actualClosedParameterRay E θ₁ (X.Y.ψ 1) →
        ∃ G∈Icc Glo Ghi,coord X.Y.ψ ⟨z₀.re,y⟩=parameterStrip E (G,θ₀)) := by
  obtain ⟨kR,K₀,hK₀,HR⟩ := actual_physical_crossing_fields hC hS hE hC₂ hC₀ hA
  obtain ⟨kG,J₀,B,hB,HG⟩ := actual_physical_green_profile (C:=C) (Λ:=Λ) hC hS
  let K := max (100*K₀) (max (2*A) (max (2*(J₀:ℝ)) (100*max 0 (Real.logb (Deg.d:ℝ) B))))
  have hK1 : 1≤K := by dsimp [K];exact (show 1≤100*K₀ by linarith).trans (le_max_left _ _)
  refine ⟨max kR kG,K,hK1,?_⟩
  intro X hX hk E hEE Φ θ₀ θ₁ a P W size L H hH hStrip q hq γ hγ hgap
  have hU : 1≤X.U := X.one_le
  have hU0 : 0≤X.U := (zero_le_one.trans hU)
  have hKq : K≤(q:ℝ) := (le_mul_of_one_le_right (by linarith) hU).trans hq
  have hK₀q : 100*K₀*X.U≤(q:ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hU0).trans hq
  have hq100 : 100≤(q:ℝ) := by nlinarith
  have hAq : A≤(q:ℝ)/2 := by
    have h := (le_max_left (2*A) _).trans ((le_max_right (100*K₀) _).trans hKq)
    linarith
  have hJq : (J₀:ℝ)≤(q:ℝ)/2 := by
    have h := (le_max_left (2*(J₀:ℝ)) _).trans ((le_max_right (2*A) _).trans ((le_max_right (100*K₀) _).trans hKq))
    linarith
  have hJqNat : 2*J₀≤q := by exact_mod_cast (show 2*(J₀:ℝ)≤(q:ℝ) by linarith)
  have hBq : Real.logb (Deg.d:ℝ) B≤(q:ℝ)/100 := by
    have h := (le_max_right (2*(J₀:ℝ)) _).trans ((le_max_right (2*A) _).trans ((le_max_right (100*K₀) _).trans hKq))
    have h' := le_max_right (0:ℝ) (Real.logb (Deg.d:ℝ) B)
    linarith
  have hKq1 : K₀*X.U≤(q:ℝ) := by linarith
  let U := K₀*X.U
  have hU1 : 0≤U := by dsimp [U];positivity
  have hUq : U≤(q:ℝ)/100 := by dsimp [U];linarith
  obtain ⟨hInj,hNoRoot⟩ := coord_injective_full_far (Real.exp_pos Λ) hA hSmall P.inj
  obtain ⟨hR₀,hR₁,hCon⟩ := HR K₀ le_rfl X hX ((le_max_left _ _).trans hk) E hEE Φ θ₀ θ₁ a P W
  have hhGreen : ∀ J:ℕ,J₀≤J→∀ v:ℂ,‖(J:ℂ)*v‖≤3*Real.pi/2→
      greenPotential Deg.d (X.Y.ψ (exp v)) 0≤B*(Deg.d:ℝ)^(-((J:ℝ)*(X.n:ℝ))) :=
    HG X.Y ((le_max_right _ _).trans hk)
  have hR₀' : ∀ s:ℝ,(q:ℝ)/3≤s→∃ z:ℂ,A≤‖z‖∧coord X.Y.ψ z=depthPoint X.n E θ₀ s ∧ ‖z-(s:ℂ)‖≤U := by
    intro s hs
    obtain ⟨z,hz,hEq,hb⟩ := hR₀ s (by dsimp [U] at hUq;linarith)
    exact ⟨z,hz.le,hEq,hb⟩
  have hR₁' : ∀ s:ℝ,(q:ℝ)/3≤s→∃ z:ℂ,A≤‖z‖∧coord X.Y.ψ z=depthPoint X.n E θ₁ s ∧ ‖z+(s:ℂ)‖≤s/2 := by
    intro s hs
    obtain ⟨z,hz,hEq,hb⟩ := hR₁ s (by dsimp [U] at hUq;linarith)
    exact ⟨z,hz.le,hEq,hb⟩
  obtain ⟨hRange,hRoot,hCut⟩ := actual_root_ray_profile_reduction Deg.hd X.Y.n_pos
    hq100 (by omega : J₀≤q/2) E hA hAq hU1 hUq hH hB hBq hInj hNoRoot hhGreen hStrip hR₀' hR₁'
  obtain ⟨T₀,hT₀,he₀,hb₀,HCon⟩ := hCon size L q hKq1 γ hγ hgap
  refine ⟨hRange,?_,hRoot,hCut⟩
  intro θ hθ
  obtain ⟨T,hT,hEq,hb⟩ := HCon θ hθ
  have hSmallPow : (Deg.d:ℝ)^(-(3*X.n:ℝ))≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega)) (by have hn:=X.Y.n_pos; push_cast; linarith)
  have hNorm : ‖T-(q:ℂ)‖≤2*U := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub T T₀ (q:ℂ)
    have h2 := mul_le_mul_of_nonneg_left hSmallPow (show 0≤K₀ by linarith)
    have h3 : K₀≤U := by dsimp [U];nlinarith
    dsimp [U] at *
    linarith
  have hRe : |T.re-q|≤2*U := by
    have h := (Complex.abs_re_le_norm (T-(q:ℂ))).trans hNorm
    simpa using h
  have hOut : coord X.Y.ψ T∉multibrotSet Deg.d := by
    rw [hEq];exact parameterStrip_outside E (height_pos Deg.hd _)
  have hIm := hStrip T hT.le hOut
  have hRect : T∈Icc ((q:ℝ)/2) (2*q) ×ℂ Icc (-1) (H+1) := by
    refine ⟨⟨?_,?_⟩,⟨by linarith [hIm.1],by linarith [hIm.2]⟩⟩ <;> linarith [(abs_le.mp hRe).1,(abs_le.mp hRe).2]
  exact ⟨T,hRect,hEq⟩

end GeneralMultibrot.ActualRootCrossingRectangle
