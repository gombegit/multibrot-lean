/-
Private general-degree Multibrot. Exact actual cusp-ray ordinary
mark transfer through the genuine analytic covering lift. A physical
approach with known intrinsic phase is lifted near the chosen real
axis label via the reflected injective ordinary logarithm. Thus the
true degree-e boundary map carries actual source marks to the actual
target ray marks. No arbitrary physical boundary extension is used.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryCircleIntervals
public import GeneralMultibrot.CanonicalReflectedPeripheralCover

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 1800000

/-- Actual virtual ordinary phase limit through arbitrary strip
approaches, not only exact radial lines. -/
theorem actual_reflected_general_phase {θ P : ℂ→ℂ} {h : ℝ}
    (R : ReflectedOrdinaryEnd θ P h) (x : ℝ) :
    Tendsto (θ∘P) (𝓝[S h] (x:ℂ)) (𝓝 (R.axisPhase x)) := by
  have hLimit : Tendsto (exp∘R.L) (𝓝[S h] (x:ℂ)) (𝓝 (exp (R.L (x:ℂ)))) :=
    (continuous_exp.comp R.Lc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [R.ax] at hLimit
  refine hLimit.congr' ?_
  have hLow : ∀ᶠ z : ℂ in 𝓝[S h] (x:ℂ),z.im<R.ρ :=
    ((continuous_im.tendsto (x:ℂ)).eventually (gt_mem_nhds (by simpa using R.ρpos))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hLow] with z hz hzi
  change exp (R.L z)=θ (P z)
  rw [R.Le (show z∈S R.ρ from ⟨hz.1,hzi⟩),R.le _ hz]

/-- A true physical approach of a compact island whose intrinsic
ordinary phase tends to the mark labeled x admits an actual lifted
tail tending to the chosen real ideal x. The holomorphic low
logarithm supplies the exact local branch and deck. -/
theorem actual_physical_approach_lifts_to_mark {A Y : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (E : ExteriorPair A φ θ) (hYA : Y⊆Aᶜ) {N : Filter ℂ} (F : AF Y N P h)
    (R : ReflectedOrdinaryEnd θ P h) (x : ℝ) {γ : ℝ→ℂ}
    (hγ : ∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈Y)
    (hPhase : Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 (R.axisPhase x))) :
    ∃ g : ℝ→ℂ,Tendsto g (𝓝[>] 0) (𝓝[S h] (x:ℂ))∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),P (g t)=γ t := by
  let q := R.axisPhase x
  have hqN : ‖q‖=1 := R.axisPhase_norm x
  have hq : q≠0 := norm_ne_zero_iff.mp (by rw [hqN];norm_num)
  let M : ℝ→ℂ := fun t=>(R.b x:ℂ)*I+log (θ (γ t)/q)
  have hratio : Tendsto (fun t=>θ (γ t)/q) (𝓝[>] (0:ℝ)) (𝓝 (1:ℂ)) := by
    have h := hPhase.div_const q
    simpa [q,hq,div_self] using h
  have hlog := (continuousAt_clog (Or.inl (show (0:ℝ)<(1:ℂ).re by simp))).tendsto.comp hratio
  have hM : Tendsto M (𝓝[>] 0) (𝓝 ((R.b x:ℂ)*I)) := by
    simpa [M] using hlog.const_add ((R.b x:ℂ)*I)
  have hExp : ∀ᶠ t in 𝓝[>] (0:ℝ),exp (M t)=θ (γ t) := hγ.mono fun t ht=>by
    have he := E.theta_maps (hYA ht)
    have hθ0 : θ (γ t)≠0 := by
      intro heq
      rw [heq] at he
      simp [exterior] at he
      linarith
    dsimp [M]
    rw [exp_add,exp_log (div_ne_zero hθ0 hq)]
    change q*(θ (γ t)/q)=θ (γ t)
    field_simp
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ),0<(M t).re := by
    filter_upwards [hExp,hγ] with t he ht
    have h : 1<‖θ (γ t)‖ := E.theta_maps (hYA ht)
    rwa [←he,norm_exp,Real.one_lt_exp_iff] at h
  let B := idealBand R.ρ
  let V := R.L '' B
  let G := invFunOn R.L B
  have hV : IsOpen V := TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (idealBand_open _) R.Ld R.Li
  obtain ⟨hGL,Gd⟩ := GeneralMultibrot.CanonicalQuadCore.inv_holo (idealBand_open _) R.Ld R.Li
  have hx : (x:ℂ)∈B := by simp [B,idealBand,R.ρpos]
  have hy : (R.b x:ℂ)*I∈V := ⟨x,hx,R.ax x⟩
  have hGx : G ((R.b x:ℂ)*I)=x := by
    rw [←R.ax x]
    exact R.Li.leftInvOn_invFunOn hx
  let g : ℝ→ℂ := G∘M
  have hG : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)) := by
    have h := ((Gd.continuousOn.continuousAt (hV.mem_nhds hy)).tendsto).comp hM
    change Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (G ((R.b x:ℂ)*I))) at h
    rwa [hGx] at h
  have hNear : ∀ᶠ t in 𝓝[>] (0:ℝ),M t∈V := hM.eventually (hV.mem_nhds hy)
  have hLow : ∀ᶠ t in 𝓝[>] (0:ℝ),g t∈S R.ρ := by
    filter_upwards [hNear,hPos] with t ht hp
    exact R.positive_image_inverse (hGL _ ht).1 (hGL _ ht).2 hp
  have hS : ∀ᶠ t in 𝓝[>] (0:ℝ),g t∈S h := hLow.mono fun t ht=>R.low_mem ht
  refine ⟨g,tendsto_nhdsWithin_iff.mpr ⟨hG,hS⟩,?_⟩
  filter_upwards [hNear,hLow,hExp,hγ] with t ht hlow hExp hγ
  have hgz : θ (P (g t))=θ (γ t) := by
    rw [←R.le _ (R.low_mem hlow),←R.Le hlow]
    change exp (R.L (G (M t)))=θ (γ t)
    rw [(hGL _ ht).2,hExp]
  rw [←E.right _ (hYA (F.maps (R.low_mem hlow))),←E.right _ (hYA hγ),hgz]

/-- The actual f-cover real boundary map takes every genuine source
physical ray mark to its genuine target ordinary ray mark. This is
the fine side label (not just whole flower class) needed by AL. -/
theorem actual_ray_intrinsic_mark_cover_transport {A A' Y Y' : Set ℂ}
    {φ θ φ' θ' P Q F T : ℂ→ℂ} {h k : ℝ} {N : Filter ℂ}
    (E : ExteriorPair A φ θ) (E' : ExteriorPair A' φ' θ')
    (hYA : Y⊆Aᶜ) (Aaf : AF Y N P h)
    (R : ReflectedOrdinaryEnd θ P h) (R' : ReflectedOrdinaryEnd θ' Q k)
    (Tm : MapsTo T (S h) (S k)) (Te : ∀ z∈S h,Q (T z)=F (P z))
    {b : ℝ→ℝ} (Tlim : ∀ x : ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)))
    (x : ℝ) {γ : ℝ→ℂ} {q' : ℂ}
    (hγ : ∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈Y)
    (hPhase : Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 (R.axisPhase x)))
    (hTarget : Tendsto (θ'∘F∘γ) (𝓝[>] 0) (𝓝 q')) :
    q'=R'.axisPhase (b x) := by
  obtain ⟨g,hg,hgP⟩ := actual_physical_approach_lifts_to_mark E hYA Aaf R x hγ hPhase
  have hTS : Tendsto (T∘g) (𝓝[>] (0:ℝ)) (𝓝[S k] (b x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(Tlim x).comp hg,
        hg.eventually self_mem_nhdsWithin |>.mono (fun t ht=>Tm ht)⟩
  have hl := (actual_reflected_general_phase R' (b x)).comp hTS
  have hEq : (θ'∘Q)∘(T∘g)=ᶠ[𝓝[>] (0:ℝ)] θ'∘F∘γ := by
    filter_upwards [hg.eventually self_mem_nhdsWithin,hgP] with t ht hP
    change θ' (Q (T (g t)))=θ' (F (γ t))
    rw [Te _ ht,hP]
  exact tendsto_nhds_unique hTarget (hl.congr' hEq)

end GeneralMultibrot.CanonicalFullContinuum
