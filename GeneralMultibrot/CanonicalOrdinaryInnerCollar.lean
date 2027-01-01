/-
Private general-degree Multibrot.
Actual inner physical exponential collar from the ordinary exterior
conformal pair. Uniform low/onto neighborhoods use infinity properness
and compact annuli only, not a continuous boundary extension.
-/
module
public import GeneralMultibrot.CanonicalFullContinuumExterior
public import GeneralMultibrot.CanonicalUniversalEndMarking

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.CanonicalIdeal (AF)
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalCoreArea (Turn inner_turn_of_physical_marking)

variable {K : Set ℂ} {φ θ : ℂ → ℂ} (E : ExteriorPair K φ θ)
include E

lemma ExteriorPair.phi_inj : InjOn φ exterior :=
  fun w hw v hv e => by rw [← E.left w hw,e,E.left v hv]

lemma ExteriorPair.phi_der (w : ℂ) (hw : w∈exterior) : deriv φ w ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn E.phi_diff (isOpen_lt continuous_const continuous_norm)
    E.phi_inj hw

lemma ExteriorPair.phi_bdd (R : ℝ) : ∃ B : ℝ, ∀ w ∈ exterior, ‖w‖ < R → ‖φ w‖ ≤ B := by
  have h1 : ∀ᶠ u in cobounded ℂ, R < ‖θ u‖ :=
    (tendsto_norm_cobounded_atTop.comp E.theta_far).eventually (eventually_gt_atTop _)
  obtain ⟨B,_,hB⟩ := (hasBasis_cobounded_norm (E:=ℂ)).eventually_iff.mp h1
  refine ⟨B,fun w hw hR => ?_⟩
  by_contra! h
  have e := hB (x:=φ w) h.le
  rw [E.left w hw] at e
  linarith

lemma ExteriorPair.theta_bdd (R : ℝ) : ∃ B : ℝ, ∀ z ∈ Kᶜ, ‖z‖ < R → ‖θ z‖ ≤ B := by
  have h1 : ∀ᶠ u in cobounded ℂ, R < ‖φ u‖ :=
    (tendsto_norm_cobounded_atTop.comp E.phi_far).eventually (eventually_gt_atTop _)
  obtain ⟨B,_,hB⟩ := (hasBasis_cobounded_norm (E:=ℂ)).eventually_iff.mp h1
  refine ⟨B,fun z hz hR => ?_⟩
  by_contra! h
  have e := hB (x:=θ z) h.le
  rw [E.right z hz] at e
  linarith

/-- Uniform near the entire K: a sufficiently low exterior circle and
all nearer circles lie in every prescribed open neighborhood of K. -/
lemma ExteriorPair.low {O : Set ℂ} (hO : IsOpen O) (hKO : K⊆O) :
    ∃ ρ > 0, ∀ w ∈ exterior, ‖w‖ < Real.exp ρ → φ w∈O := by
  obtain ⟨B,hB⟩ := E.phi_bdd 2
  have hc : IsCompact (closedBall (0:ℂ) B ∩ Oᶜ) :=
    (isCompact_closedBall _ _).inter_right hO.isClosed_compl
  have hsub : closedBall (0:ℂ) B ∩ Oᶜ ⊆ Kᶜ :=
    fun u hu h => hu.2 (hKO h)
  obtain ⟨m,hm1,hm⟩ : ∃ m : ℝ, 1 < m ∧ ∀ u∈closedBall (0:ℂ) B ∩ Oᶜ,
      m ≤ ‖θ u‖ := by
    rcases (closedBall (0:ℂ) B ∩ Oᶜ).eq_empty_or_nonempty with h|hne
    · exact ⟨2,one_lt_two,by rw [h]; simp⟩
    · obtain ⟨u,hu,hm⟩ := hc.exists_isMinOn hne (E.theta_diff.continuousOn.mono hsub).norm
      exact ⟨_,E.theta_maps (hsub hu),hm⟩
  refine ⟨Real.log (min m 2),Real.log_pos (lt_min hm1 one_lt_two),fun w hw hwm => ?_⟩
  rw [Real.exp_log (by linarith [lt_min hm1 one_lt_two])] at hwm
  by_contra h
  have e := hm (φ w) ⟨by simpa using hB w hw (hwm.trans_le (min_le_right _ _)),h⟩
  rw [E.left w hw] at e
  exact (not_le.mpr (hwm.trans_le (min_le_left _ _))) e

/-- Conversely every actual point of K has arbitrarily small neighborhoods
in which the exterior image norm is arbitrarily close to 1. Compactness
of a genuine inverse annulus suffices; no local connectivity assumed. -/
lemma ExteriorPair.near {x : ℂ} (hx : x∈K) {R : ℝ} (hR : 1 < R) :
    ∀ᶠ u in 𝓝 x, u∉K → ‖θ u‖<R := by
  obtain ⟨B,hB⟩ := E.theta_bdd (‖x‖+1)
  let C : Set ℂ := closedBall (0:ℂ) B ∩ {w | R ≤ ‖w‖}
  have hc : IsCompact C := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hCe : C ⊆ exterior := fun _ hw => hR.trans_le hw.2
  have hI : IsCompact (φ '' C) := hc.image_of_continuousOn (E.phi_diff.continuousOn.mono hCe)
  have hxI : x ∉ φ '' C := by
    rintro ⟨w,hw,rfl⟩
    exact E.phi_maps (hCe hw) hx
  filter_upwards [hI.isClosed.isOpen_compl.mem_nhds hxI,
    (continuous_norm.continuousAt (x:=x)).eventually_lt_const (show ‖x‖ < ‖x‖+1 by linarith)] with u h1 h2
  intro hu
  by_contra! h
  have hn : ‖u‖ < ‖x‖+1 := h2
  exact h1 ⟨θ u,⟨mem_closedBall_zero_iff.mpr (hB u hu hn),h⟩,E.right u hu⟩

/-- The actual ordinary physical collar of any hole in a bounded domain
that contains a full neighborhood of that hole in its relative exterior. -/
theorem physical_inner_collar {Y : Set ℂ} (hY : Y⊆Kᶜ) (hYb : IsBounded Y)
    (nearY : ∃ O, IsOpen O ∧ K⊆O ∧ O\K⊆Y) :
    ∃ ρ : ℝ, PhysicalCollar Y (𝓝ˢ K) (fun ζ=>φ (exp ζ)) θ ρ := by
  obtain ⟨O,hO,hKO,hOY⟩ := nearY
  obtain ⟨ρ,hρ,hfar⟩ := E.low hO hKO
  have hm : MapsTo exp (vertical ρ) exterior := fun ζ hz => one_lt_exp_of hz
  have hmg : MapsTo (fun ζ=>φ (exp ζ)) (vertical ρ) Y := fun ζ hz =>
    hOY ⟨hfar _ (hm hz) (exp_lt_of hz),E.phi_maps (hm hz)⟩
  have hg : DifferentiableOn ℂ (fun ζ=>φ (exp ζ)) (vertical ρ) :=
    E.phi_diff.comp differentiable_exp.differentiableOn hm
  have hθ : DifferentiableOn ℂ θ Y := E.theta_diff.mono hY
  have hθb : ∃ M : ℝ, ∀ w∈Y, ‖θ w‖ ≤ M := by
    obtain ⟨R,hR⟩ := hYb.exists_norm_le
    obtain ⟨B,hB⟩ := E.theta_bdd (R+1)
    exact ⟨B,fun w hw => hB w (hY hw) (by linarith [hR w hw])⟩
  refine ⟨ρ,hρ,hg,?_,hmg,?_,hθ,(fun w hw=>E.theta_maps (hY hw)),hθb,
    (fun z hz=>E.left _ (hm hz)),?_,?_⟩
  · intro ζ hz
    have hf := (E.phi_diff.differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (hm hz))).hasDerivAt.comp ζ
      (hasDerivAt_exp ζ)
    change deriv (φ ∘ exp) ζ ≠ 0
    rw [hf.deriv]
    exact mul_ne_zero (E.phi_der _ (hm hz)) (exp_ne_zero _)
  · intro ζ hz
    rw [exp_add,exp_two_pi_mul_I,mul_one]
  · intro S hS
    obtain ⟨V,hVo,hKV,hVS⟩ := mem_nhdsSet_iff_exists.mp hS
    obtain ⟨t,ht,hV⟩ := E.low hVo hKV
    refine ⟨t,ht,fun ζ hz hzt => hVS (hV _ (hm hz) ?_)⟩
    rw [Complex.norm_exp]
    exact Real.exp_lt_exp.mpr hzt
  · intro t ht
    let u := min t ρ
    have hu : 0 < u := lt_min ht hρ
    have hR : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
    let V : Set ℂ := interior {z | z∉K → ‖θ z‖<Real.exp u}
    have hKV : K⊆V := fun x hx => mem_interior_iff_mem_nhds.mpr (E.near hx hR)
    refine ⟨V,isOpen_interior.mem_nhdsSet.mpr hKV,fun z hz => ?_⟩
    have hzK : z∈Kᶜ := hY hz.2
    have hn := E.theta_maps hzK
    have hlt := interior_subset hz.1 hzK
    have h0 : θ z ≠ 0 := norm_pos_iff.mp (one_pos.trans hn)
    refine ⟨log (θ z),?_,?_⟩
    · change 0 < (log (θ z)).re ∧ (log (θ z)).re < u
      rw [log_re]
      exact ⟨Real.log_pos hn,(Real.log_lt_iff_lt_exp (one_pos.trans hn)).mpr hlt⟩
    · change φ (exp (log (θ z))) = z
      rw [exp_log h0,E.right z hzK]

omit E in
/-- Actual universal marked collar and its full inner derivative
turn for every full hole, not merely a conditional area estimate. -/
theorem actual_inner_end {K Y : Set ℂ} (hK : IsCompact K)
    (hconn : IsPreconnected K) (hFull : IsPreconnected Kᶜ) (hnt : K.Nontrivial)
    (hY : IsOpen Y) (hYK : Y⊆Kᶜ) (hYb : IsBounded Y)
    (nearY : ∃ O, IsOpen O ∧ K⊆O ∧ O\K⊆Y)
    {p : ℂ → ℂ} (A : GeneralMultibrot.BoundedUniversalCoverCore.DCov (ball (0:ℂ) 1) p Y)
    (ps : ∀ z∈Y, ∃ u∈ball (0:ℂ) 1,p u=z) :
    ∃ P h, AF Y (𝓝ˢ K) P h ∧
      (∀ t>0, ∃ O∈𝓝ˢ K, O∩Y⊆P '' S (min t h)) ∧ Turn P h (-1) := by
  obtain ⟨φ,θ,E⟩ := exterior_pair_exists hK hconn hFull hnt
  obtain ⟨ρ,C⟩ := physical_inner_collar E hYK hYb nearY
  obtain ⟨P,h,U⟩ := exists_universal_end hY A ps C
  obtain ⟨lam,hlam,hlim⟩ := E.phi_norm
  refine ⟨P,h,U.af,U.onto,inner_turn_of_physical_marking hK hFull U.af
    (fun z hz => hYK (U.af.maps hz)) ?_⟩
  intro y hy hyh a ha
  exact U.physical_winding (fun z hz=>E.theta_maps (hYK hz))
    (fun z hz=>E.right _ (hYK hz)) E.phi_diff
    (fun w hw he=>E.phi_maps hw (he ▸ ha)) hlam hlim y hy hyh

end GeneralMultibrot.CanonicalFullContinuum
