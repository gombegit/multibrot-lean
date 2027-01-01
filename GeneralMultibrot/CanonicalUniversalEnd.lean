/-
Private general-degree Multibrot.
Actual marked universal annular end chart from a genuine bounded
universal disk covering and physical exponential collar. The finite
height, side, local injectivity and neighborhood coverage are derived,
not assumed. The exterior coordinate's logarithm has exact deck -1.
-/
module
public import GeneralMultibrot.CanonicalStripFinite
public import GeneralMultibrot.CanonicalAF

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.CanonicalIdeal (AF af_of_actual_cover)

structure PhysicalCollar (Y : Set ℂ) (N : Filter ℂ) (g θ : ℂ → ℂ) (ρ : ℝ) : Prop where
  rho_pos : 0 < ρ
  diff : DifferentiableOn ℂ g (vertical ρ)
  der : ∀ z ∈ vertical ρ, deriv g z ≠ 0
  maps : MapsTo g (vertical ρ) Y
  period : ∀ z ∈ vertical ρ, g (z+2*π*I) = g z
  theta_diff : DifferentiableOn ℂ θ Y
  theta_norm : ∀ w ∈ Y, 1 < ‖θ w‖
  theta_bound : ∃ M : ℝ, ∀ w ∈ Y, ‖θ w‖ ≤ M
  marked : ∀ z ∈ vertical ρ, θ (g z) = exp z
  low : ∀ O ∈ N, ∃ ε > 0, ∀ z ∈ vertical ρ, z.re < ε → g z ∈ O
  onto : ∀ t > 0, ∃ O ∈ N, O ∩ Y ⊆ g '' vertical (min t ρ)

structure UniversalEnd (Y : Set ℂ) (N : Filter ℂ) (θ P : ℂ → ℂ) (h : ℝ) : Prop where
  af : AF Y N P h
  onto : ∀ t > 0, ∃ O ∈ N, O ∩ Y ⊆ P '' S (min t h)
  log_mark : ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (S h) ∧
    (∀ z ∈ S h, exp (l z) = θ (P z)) ∧
    ∀ z ∈ S h, l (z+1) = l z - 2*π*I

/-- Marked global periodic covering of the physical exterior, with
actual low end embedded modulo one and generating winding -1. -/
theorem exists_universal_end {Y : Set ℂ} (hY : IsOpen Y) {N : Filter ℂ}
    {p g θ : ℂ → ℂ} (A : DCov (ball (0:ℂ) 1) p Y)
    (ps : ∀ w ∈ Y, ∃ z ∈ ball (0:ℂ) 1, p z = w)
    {ρ : ℝ} (C : PhysicalCollar Y N g θ ρ) :
    ∃ P h, UniversalEnd Y N θ P h := by
  have hζ₀ := vertical_middle C.rho_pos
  obtain ⟨a,ha,hpa⟩ := ps _ (C.maps hζ₀)
  obtain ⟨T,T',Φ,D⟩ := exists_collar_deck hY A C.rho_pos C.diff C.maps C.period
    C.theta_diff.continuousOn (fun w hw he => by have := C.theta_norm w hw; rw [he,norm_zero] at this; linarith)
    C.marked ha hpa
  obtain ⟨J,hJ,χ,ξ,χd,χm,ξd,ξm,hχξ,hξχ,hχT⟩ := exists_strip D.aut D.nofixed
  let q : ℂ → ℂ := p ∘ χ
  let Ψ : ℂ → ℂ := ξ ∘ Φ
  have hJo := hJ.isOpen
  have hS : IsOpen (re ⁻¹' J : Set ℂ) := hJo.preimage continuous_re
  have hqd : DifferentiableOn ℂ q (re ⁻¹' J) := A.diff.comp χd χm
  have hqm : MapsTo q (re ⁻¹' J) Y := A.maps.comp χm
  have hqp : ∀ s : ℂ, s.re ∈ J → q (s+2*π*I) = q s := fun s hs => by
    change p (χ (s+2*π*I)) = p (χ s)
    rw [hχT s hs,D.deckT _ (χm hs)]
  have hΨd : DifferentiableOn ℂ Ψ (vertical ρ) := ξd.comp D.liftDiff D.maps
  have hΨm : MapsTo Ψ (vertical ρ) (re ⁻¹' J) := ξm.comp D.maps
  have hqΨ : ∀ ζ ∈ vertical ρ, q (Ψ ζ) = g ζ := fun ζ hz => by
    change p (χ (ξ (Φ ζ))) = g ζ
    rw [hξχ _ (D.maps hz),D.lift ζ hz]
  have hΨder : ∀ ζ ∈ vertical ρ, deriv Ψ ζ ≠ 0 := fun ζ hz hn => by
    have h1 := (hqd.differentiableAt (hS.mem_nhds (hΨm hz))).hasDerivAt.comp ζ
      (hΨd.differentiableAt ((vertical_open ρ).mem_nhds hz)).hasDerivAt
    have h2 := h1.congr_of_eventuallyEq (by filter_upwards [(vertical_open ρ).mem_nhds hz] with z hz' using (hqΨ z hz').symm)
    have h3 := h2.unique (C.diff.differentiableAt ((vertical_open ρ).mem_nhds hz)).hasDerivAt
    rw [hn,mul_zero] at h3
    exact C.der ζ hz h3.symm
  have E : Eqv J ρ Ψ := by
    refine ⟨C.rho_pos,hJo,hJ.ordConnected,hΨd.continuousOn,hΨm,?_,?_⟩
    · intro ζ hz V hV
      have hd := (hΨd.analyticAt ((vertical_open ρ).mem_nhds hz)).hasStrictDerivAt
      rw [← hd.map_nhds_eq (hΨder ζ hz)]
      exact image_mem_map hV
    · intro ζ hz
      have hs := hΨm hz
      have hs' : Ψ ζ+2*π*I ∈ re ⁻¹' J := by
        change (Ψ ζ+2*π*I).re ∈ J
        simpa using hs
      have h1 := hχT _ hs
      have h2 := hχξ (Ψ ζ+2*π*I) hs'
      rw [h1] at h2
      change ξ (T (χ (ξ (Φ ζ)))) = _ at h2
      rw [hξχ _ (D.maps hz),← D.eqv ζ hz] at h2
      exact h2
  obtain ⟨⟨B,hB,rfl⟩,hleft,L,Ld,Le,Lp⟩ :=
    strip_finite C.theta_diff C.theta_norm C.theta_bound hJ hqd hqm hqp E
      (fun ζ hz => by rw [hqΨ ζ hz,C.marked ζ hz])
  let h : ℝ := B/(2*π)
  have hh : 0 < h := by positivity
  let v : ℂ → ℂ := fun z => -(2*π*I)*z
  let w : ℂ → ℂ := fun s => I*s/(2*π)
  have vr (z : ℂ) : (v z).re = 2*π*z.im := by simp [v]
  have wi (s : ℂ) : (w s).im = s.re/(2*π) := by
    dsimp [w]
    rw [show I*s/(2*π) = I*s/((2*π:ℝ):ℂ) by push_cast; rfl,div_ofReal_im]
    simp
  have vm : MapsTo v (S h) (re ⁻¹' Ioo 0 B) := fun z hz => by
    change (v z).re ∈ Ioo 0 B
    rw [vr]
    have h2 := hz.2
    change z.im < B/(2*π) at h2
    rw [lt_div_iff₀ (by positivity)] at h2
    exact ⟨mul_pos (by positivity) hz.1,by linarith⟩
  have wm : MapsTo w (re ⁻¹' Ioo 0 B) (S h) := fun s hs => by
    refine ⟨?_,?_⟩ <;> rw [wi]
    · exact div_pos hs.1 (by positivity)
    · exact div_lt_div_of_pos_right hs.2 (by positivity)
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have wv (z : ℂ) : w (v z) = z := by
    dsimp [w,v]; field_simp; linear_combination (-z)*I_sq
  have vw (s : ℂ) : v (w s) = s := by
    dsimp [w,v]; field_simp; linear_combination (-s)*I_sq
  let P : ℂ → ℂ := fun z => q (v z)
  have Pv : DifferentiableOn ℂ P (S h) := hqd.comp (by dsimp [v]; fun_prop) vm
  have Pm : MapsTo P (S h) Y := hqm.comp vm
  have χcov : DCov (re ⁻¹' Ioo 0 B) χ (ball (0:ℂ) 1) :=
    DCov.of_inv hS χd ξd χm ξm hχξ hξχ
  have vcov : DCov (S h) v (re ⁻¹' Ioo 0 B) :=
    DCov.of_inv (isOpen_S h) (by dsimp [v]; fun_prop) (by dsimp [w]; fun_prop)
      vm wm (fun z _ => wv z) (fun s _ => vw s)
  have Ac : DCov (S h) P Y := by
    change DCov (S h) ((p ∘ χ) ∘ v) Y
    exact (A.comp isOpen_ball hS χcov).comp hS (isOpen_S h) vcov
  have hPs : Surjective Pm.restrict := by
    rintro ⟨s,hs⟩
    obtain ⟨z,hz,hp⟩ := ps s hs
    refine ⟨⟨w (ξ z),wm (ξm hz)⟩,Subtype.ext ?_⟩
    change p (χ (v (w (ξ z)))) = s
    rw [vw,hξχ z hz,hp]
  have Pper : ∀ z ∈ S h, P (z+1) = P z := fun z hz => by
    change q (v (z+1)) = q (v z)
    have hs : (v z - 2*π*I).re ∈ Ioo 0 B := by
      have := vm hz
      simpa using this
    have he := hqp _ hs
    have hv : v (z+1) = v z-2*π*I := by dsimp [v]; ring
    rw [hv]
    simpa using he.symm
  have coverLow : ∀ η > 0, ∃ x₁ ∈ Ioo 0 B, ∀ s ∈ re ⁻¹' Ioo 0 B,
      s.re < x₁ → ∃ ζ ∈ vertical (min η ρ), Ψ ζ = s := fun η hη =>
    E.cover hleft (lt_min hη C.rho_pos)
  have low : ∀ O ∈ N, ∃ ε > 0, ∀ z ∈ S h, z.im < ε → P z ∈ O := by
    intro O hO
    obtain ⟨η,hη,ho⟩ := C.low O hO
    obtain ⟨x₁,hx₁,hcv⟩ := coverLow η hη
    refine ⟨x₁/(2*π),div_pos hx₁.1 (by positivity),fun z hz hz' => ?_⟩
    obtain ⟨ζ,hζ,he⟩ := hcv _ (vm hz) (by rw [vr]; rw [lt_div_iff₀ (by positivity)] at hz'; linarith)
    change q (v z) ∈ O
    rw [← he,hqΨ _ (vstrip_mono (min_le_right _ _) hζ)]
    exact ho _ (vstrip_mono (min_le_right _ _) hζ) (hζ.2.trans_le (min_le_left _ _))
  have inj : ∃ ε > 0, ∀ z ∈ S h, ∀ z' ∈ S h, z.im < ε → z'.im < ε →
      P z = P z' → ∃ n : ℤ, z' = z+n := by
    obtain ⟨x₁,hx₁,hcv⟩ := coverLow ρ C.rho_pos
    refine ⟨x₁/(2*π),div_pos hx₁.1 (by positivity),fun z hz z' hz' hl hl' he => ?_⟩
    have hb (z : ℂ) (h : z.im < x₁/(2*π)) : (v z).re < x₁ := by
      rw [vr]
      rw [lt_div_iff₀ (by positivity)] at h
      linarith
    obtain ⟨ζ,hζ,hz0⟩ := hcv _ (vm hz) (hb z hl)
    obtain ⟨ζ',hζ',hz0'⟩ := hcv _ (vm hz') (hb z' hl')
    have ha := vstrip_mono (min_le_right _ _) hζ
    have ha' := vstrip_mono (min_le_right _ _) hζ'
    have heq : g ζ' = g ζ := by rw [← hqΨ _ ha',← hqΨ _ ha,hz0',hz0]; exact he.symm
    have hexp : exp ζ' = exp ζ := by rw [← C.marked _ ha',← C.marked _ ha,heq]
    obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp hexp
    have hn' : ζ' = ζ + n*(2*π*I) := by
      first | exact hn | (rw [hn]; push_cast; ring)
    have e := E.eqv_int ha n
    rw [← hn',hz0,hz0'] at e
    refine ⟨-n,?_⟩
    apply mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero))
    change v z' = v (z+(-n:ℤ))
    rw [e]
    dsimp [v]
    push_cast
    ring
  have AF' : AF Y N P h :=
    af_of_actual_cover hh Pv Ac.der Pm (Ac.isCov (isOpen_S h) hY) (by exact hPs)
      Pper low inj
  refine ⟨P,h,AF',?_,?_⟩
  · intro t ht
    have hx : 2*π*min t h ∈ Ioo 0 B ∨ 2*π*min t h = B := by
      have hm : 0 < min t h := lt_min ht hh
      have hle : min t h ≤ h := min_le_right _ _
      have h₁ : 0 < 2*π*min t h := by positivity
      have h₂ : 2*π*min t h ≤ B := by
        rw [show B = 2*π*h by dsimp [h]; field_simp]
        gcongr
      rcases h₂.lt_or_eq with lt | eq
      · exact Or.inl ⟨h₁,lt⟩
      · exact Or.inr eq
    have hcut : π*min t h ∈ Ioo 0 B := by
      have h₁ : 0 < π*min t h := by positivity
      refine ⟨h₁,?_⟩
      rcases hx with hp | hp
      · linarith [hp.2]
      · linarith
    obtain ⟨η,hη,hleftη⟩ := hleft _ hcut
    obtain ⟨O,hO,hO'⟩ := C.onto η hη
    refine ⟨O,hO,fun s hs => ?_⟩
    obtain ⟨ζ,hζ,rfl⟩ := hO' hs
    have ha := vstrip_mono (min_le_right _ _) hζ
    have hm := hΨm ha
    have hz : w (Ψ ζ) ∈ S (min t h) := by
      refine ⟨(wm hm).1,?_⟩
      rw [wi,div_lt_iff₀ (by positivity)]
      have hlt := hleftη _ ha (hζ.2.trans_le (min_le_left _ _))
      linarith [mul_pos Real.pi_pos (lt_min ht hh)]
    refine ⟨w (Ψ ζ),hz,?_⟩
    change q (v (w (Ψ ζ))) = g ζ
    rw [vw,hqΨ _ ha]
  · refine ⟨fun z => L (v z), Ld.comp (by dsimp [v]; fun_prop) vm,
      fun z hz => Le _ (vm hz),fun z hz => ?_⟩
    have hs : (v z-2*π*I).re ∈ Ioo 0 B := by simpa using vm hz
    have he := Lp _ hs
    have hv : v (z+1) = v z-2*π*I := by dsimp [v]; ring
    change L (v (z+1)) = L (v z) - 2*π*I
    rw [hv]
    have e : v z-2*π*I+2*π*I = v z := by ring
    rw [e] at he
    linear_combination -he

end GeneralMultibrot.CanonicalDeckStrip
