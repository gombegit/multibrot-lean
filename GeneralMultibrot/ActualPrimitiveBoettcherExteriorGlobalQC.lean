/- Actual full exterior Böttcher cross maps extend to global QC
on every strict positive Green collar. This supplies global
round comparison candidates for calibrated annular fragments;
no boundary extension to the filled Julia set is used. -/
module
public import GeneralMultibrot.ActualPrimitiveExternalGlobalPatch
public import GeneralMultibrot.RigidityExteriorNormalization
public import GeneralMultibrot.ActualPrimitiveExteriorMating
public import GeneralMultibrot.ActualB13ReciprocalAnalyticGerm
public import GeneralMultibrot.ActualAKLSPolynomialQCLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveExternalGlobalPatch
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualPrimitiveBoettcherExteriorGlobalQC
set_option maxHeartbeats 5500000

theorem actual_globalChi_QC_outer_extension {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {R:ℝ}(hR:1<R):
    ∃E:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic E β∧
      ∀w:ℂ,R≤‖w‖→E w=globalChi d hd y w:=by
  let χ:=globalChi d hd y
  let V:Set ℂ:={w|1<‖w‖}
  let K:=filledJuliaSet d y
  have hV:IsOpen V:=isOpen_lt continuous_const continuous_norm
  have hχ:DifferentiableOn ℂ χ V:=globalChi_holomorphic d hd hy
  have h0:greenPotential d y 0=0:=greenPotential_zero_of_mem hd hy
  have hround (w:ℂ)(hw:w∈V):(y,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖w‖;rwa[h0,Real.exp_zero]
  have hχm:MapsTo χ V Kᶜ:=by
    intro w hw
    have he:χ w∈{z:ℂ|greenPotential d y 0<greenPotential d y z}:=
      (globalChart d hd).chi_maps (y,w) (hround w hw)
    rwa[actual_domain_eq_basin d hd hy] at he
  have hχ0:∀w∈V,χ w≠0:=by
    intro w hw he
    have h:=hχm hw
    rw[he] at h
    exact h ((mem_multibrotSet_iff_zero_mem_filled d y).1 hy)
  have hχi:InjOn χ V:=by
    intro a ha b hb he
    have hh₁:globalPhi d hd y (χ a)=a:=(globalChart d hd).phi_chi (y,a) (hround a ha)
    have hh₂:globalPhi d hd y (χ b)=b:=(globalChart d hd).phi_chi (y,b) (hround b hb)
    rw[he] at hh₁;exact hh₁.symm.trans hh₂
  let g:=reciprocalGerm χ
  have hg0:g 0=0:=by simp[g,reciprocalGerm]
  have hRat:Tendsto (fun w=>χ w/w) (cobounded ℂ) (𝓝 1):=
    GeneralMultibrot.ActualPrincipalStraightening.principal_ratio_one
      (globalChi_principal_normalization d hd hy)
  obtain ⟨_,hgD,hgi⟩:=actual_reciprocal_analytic_germ (by norm_num:0<(1:ℝ))
    hχ hχi hχ0 one_ne_zero hRat
  have hgD':DifferentiableOn ℂ g (ball (0:ℂ) 1):=by simpa[g] using hgD
  have hgi':InjOn g (ball (0:ℂ) 1):=by simpa[g] using hgi
  let C:=closedBall (0:ℂ) (1/R)
  have hR0:0<R:=zero_lt_one.trans hR
  have hCU:C⊆ball (0:ℂ) 1:=closedBall_subset_ball (by rw[div_lt_one hR0];exact hR)
  obtain ⟨E,β,hE,hEx⟩:=actual_reciprocal_compact_exterior_extension
    (J:=χ) (O:={w:ℂ|R≤‖w‖}) isOpen_ball
    ((convex_ball (0:ℂ) (1:ℝ)).isSimplyConnected ⟨0,mem_ball_self one_pos⟩)
    isBounded_ball (isCompact_closedBall _ _) (mem_closedBall_self (by positivity)) hCU hgD' hgi' hg0
    (fun z hz=>by
      have hz0:z≠0:=norm_pos_iff.1 (hR0.trans_le hz)
      refine ⟨?_,hz0,?_⟩
      · rw[mem_closedBall_zero_iff,norm_inv,one_div]
        exact (inv_le_inv₀ (hR0.trans_le hz) hR0).2 hz
      · rw[show g z⁻¹=(χ ((z⁻¹)⁻¹))⁻¹ from if_neg (inv_ne_zero hz0),inv_inv])
  exact ⟨E,β,hE,fun w hw=>hEx hw⟩


/-- Make the actual full exterior coordinate fix the critical origin
without changing any point in the prescribed strict round collar. -/
theorem actual_globalChi_QC_origin_extension {d:ℕ}(hd:2≤d){y:ℂ}
    (hy:y∈multibrotSet d){R:ℝ}(hR:1<R):
    ∃E:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic E β∧E 0=0∧
      ∀w:ℂ,R≤‖w‖→E w=globalChi d hd y w:=by
  obtain ⟨G,βG,hG,hGx⟩:=actual_globalChi_QC_outer_extension hd hy hR
  have hR0:0<R:=zero_lt_one.trans hR
  have hG0:G.symm 0∈ball (0:ℂ) R:=by
    by_contra h
    have hFar:R≤‖G.symm 0‖:=by
      simpa[mem_ball_zero_iff,not_lt] using h
    have hRound:(y,G.symm 0)∈dynamicalRound d:=by
      change Real.exp (greenPotential d y 0)<‖G.symm 0‖
      rw[greenPotential_zero_of_mem hd hy,Real.exp_zero]
      exact hR.trans_le hFar
    have h:= (globalChart d hd).chi_maps (y,G.symm 0) hRound
    change greenPotential d y 0<greenPotential d y
      (globalChi d hd y (G.symm 0)) at h
    rw[←hGx _ hFar,G.apply_symm_apply] at h
    exact (lt_irrefl _) h
  obtain ⟨βI,hβI,_⟩:=GeneralMultibrot.ActualAKLSPolynomialQCLift.actual_affine_QC_one
    (a:=1) one_ne_zero 0
  have hI:IsQCAnalytic (⇑(Homeomorph.refl ℂ)) βI:=by simpa only [one_mul,add_zero] using! hβI
  have hInside:(Homeomorph.refl ℂ) '' ({0}:Set ℂ) ⊆
      G '' ball (0:ℂ) R:=by
    rintro z ⟨w,hw,rfl⟩
    have hw0:w=0:=by simpa using hw
    subst w
    exact ⟨G.symm 0,hG0,G.apply_symm_apply 0⟩
  obtain ⟨E,β,hE,⟨V,hV,hLV,hEq⟩,hEx⟩:=
    actual_hybrid_overwrite_inside_actual_cell
      (U:=ball (0:ℂ) R) (L:=({0}:Set ℂ)) isOpen_ball
      ((convex_ball (0:ℂ) R).isSimplyConnected ⟨0,mem_ball_self hR0⟩)
      isBounded_ball isCompact_singleton (singleton_nonempty 0)
      (singleton_subset_iff.mpr (mem_ball_self hR0)) hG hI hInside
  refine ⟨E,β,hE,hEq (hLV (mem_singleton 0)),?_⟩
  intro w hw
  exact (hEx (by simpa[mem_ball_zero_iff,not_lt] using hw)).trans (hGx w hw)

/-- Simultaneous global QC extension of the true exterior
coordinate and its inverse on the same strict round collar. -/
theorem actual_boettcher_QC_extension_pair {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {R:ℝ}(hR:1<R):
    ∃E:ℂ≃ₜℂ,∃β γ:BeltramiCoeff,IsQCAnalytic E β∧IsQCAnalytic E.symm γ∧E 0=0∧
      (∀w:ℂ,R≤‖w‖→E w=globalChi d hd y w)∧
      ∀z∉filledJuliaSet d y,R≤‖globalPhi d hd y z‖→E.symm z=globalPhi d hd y z:=by
  obtain ⟨E,β,hE,hE0,hOut⟩:=actual_globalChi_QC_origin_extension hd hy hR
  have hEh:hE.1.1.homeomorph (⇑E)=E:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γ,hI⟩:=hE.inverse_isQCAnalytic
  rw[hEh] at hI
  refine ⟨E,β,γ,hE,hI,hE0,hOut,?_⟩
  intro z hz hFar
  apply E.injective
  rw[E.apply_symm_apply,hOut _ hFar]
  exact ((globalChart d hd).chi_phi (y,z) (by
    change greenPotential d y 0<greenPotential d y z
    rw[greenPotential_zero_of_mem hd hy]
    exact greenPotential_pos_of_not_mem_filled hd hz)).symm

theorem actual_cross_QC_outer_extension {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d){R:ℝ}(hR:1<R):
    ∃J:ℂ≃ₜℂ,∃δ:BeltramiCoeff,IsQCAnalytic J δ∧J 0=0∧
      ∀z∉filledJuliaSet d a,R≤‖globalPhi d hd a z‖→J z=cross d hd a b z:=by
  obtain ⟨E,β,γ,hE,hEI,hE0,hEx,hEi⟩:=actual_boettcher_QC_extension_pair hd ha hR
  obtain ⟨F,η,θ,hF,hFI,hF0,hFx,hFi⟩:=actual_boettcher_QC_extension_pair hd hb hR
  obtain ⟨δ,hJ⟩:=qc_comp hF hEI
  let J:=E.symm.trans F
  refine ⟨J,δ,hJ,?_,?_⟩
  · change F (E.symm 0)=0
    have h : E.symm 0 = 0 := by simpa only [hE0] using E.symm_apply_apply 0
    rw [h, hF0]
  · intro z hz hFar
    change F (E.symm z)=globalChi d hd b (globalPhi d hd a z)
    rw[hEi z hz hFar,hFx _ hFar]
end GeneralMultibrot.ActualPrimitiveBoettcherExteriorGlobalQC
