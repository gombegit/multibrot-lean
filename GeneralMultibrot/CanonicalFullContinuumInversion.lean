/-
Private general-degree Multibrot.
Arbitrary nontrivial compact full connected planar continuum, possibly
empty interior, without local connectivity. Inversion at any point of
the continuum gives a simply connected proper domain including infinity.
The no-holes proof uses the checked compact-component separation theorem,
not an assumed Riemann-map boundary extension.
-/
module
public import GeneralMultibrot.PrimitiveHullInversion
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import GeneralMultibrot.TauCeti.Topology.ConnectedComponents

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitiveHullInversion

/-- Unlike the prior finite-hull version, connectedness of the inverted
exterior uses a point of the full compact continuum, not its interior. -/
theorem inverted_connected {K : Set ℂ} (hK : IsCompact K) {p : ℂ}
    (hp : p ∈ K) (hconn : IsPreconnected Kᶜ) :
    IsConnected (invertedExterior K p) := by
  have hUb : ¬ IsBounded Kᶜ := fun h => NormedSpace.unbounded_univ ℝ ℂ
    (by simpa using h.union hK.isBounded)
  have hcont : ContinuousOn (fun z : ℂ => (z-p)⁻¹) Kᶜ :=
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz =>
      sub_ne_zero.mpr fun e => hz (e.symm ▸ hp)
  refine ⟨⟨0,zero_mem_invertedExterior K p⟩,?_⟩
  have himg := hconn.image _ hcont
  refine himg.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  rw [TauCeti.closure_image_inv_sub hUb]
  exact mem_insert _ _

lemma inv_mem_complement {K : Set ℂ} {p z : ℂ}
    (hz : z∈K) (hne : z ≠ p) :
    (z-p)⁻¹ ∉ invertedExterior K p := by
  intro h
  have hn : (z-p)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hne)
  have he := (inverted_mem_iff hn).mp h
  rw [inv_inv,add_sub_cancel] at he
  exact he hz

/-- The inverse of any bounded component of the inverted continuum
would be cut out inside the original compact connected K by a relatively
open and closed subset missing p. This is the required boundary-bumping
argument and does not assume K or its boundary is locally connected. -/
theorem all_complement_components_unbounded {K : Set ℂ} (hK : IsCompact K)
    (hconn : IsPreconnected K) {p : ℂ} (hp : p∈K)
    {u : ℂ} (hu : u ∉ invertedExterior K p) :
    ¬ IsBounded (connectedComponentIn (invertedExterior K p)ᶜ u) := by
  intro hb
  let Y := invertedExterior K p
  let F := Yᶜ
  have hY := invertedExterior_open hK p
  have hFc : IsClosed F := hY.isClosed_compl
  have hCc : IsCompact (connectedComponentIn F u) :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hFc.connectedComponentIn,hb⟩)
  obtain ⟨V,hVo,hCV,hVc,hVF⟩ := hFc.exists_isOpen_isCompact_closure_disjoint_frontier hCc
  have huF : u∈F := hu
  have huV : u∈V := hCV (mem_connectedComponentIn huF)
  have hu0 : u ≠ 0 := fun e => hu (e.symm ▸ zero_mem_invertedExterior K p)
  let z := p+u⁻¹
  have hzK : z∈K := by by_contra h; exact hu ((inverted_mem_iff hu0).mpr h)
  have hzp : z ≠ p := by
    dsimp [z]
    intro e
    have he : u⁻¹ = 0 := add_left_cancel (a:=p) (b:=u⁻¹) (c:=0) (by simpa using e)
    exact inv_ne_zero hu0 he
  have hzV : (z-p)⁻¹ ∈ V := by dsimp [z]; rwa [add_sub_cancel_left,inv_inv]
  let O : Set ℂ := {w | w≠p ∧ (w-p)⁻¹∈V}
  have hO : IsOpen O := by
    have hc : ContinuousOn (fun w : ℂ => (w-p)⁻¹) ({p}ᶜ : Set ℂ) :=
      ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun w hw => sub_ne_zero.mpr (by simpa using hw)
    exact hc.isOpen_inter_preimage isClosed_singleton.isOpen_compl hVo
  have hpO : p∉closure O := by
    obtain ⟨B,hB⟩ := (hVc.isBounded.subset subset_closure).exists_norm_le
    have hr : 0 < 1/(|B|+1) := by positivity
    intro hpc
    have hn := mem_closure_iff_nhds.mp hpc (ball p (1/(|B|+1))) (ball_mem_nhds p hr)
    obtain ⟨w,hwB,hwO⟩ := hn
    have hne : ‖w-p‖ > 0 := norm_pos_iff.mpr (sub_ne_zero.mpr hwO.1)
    have hlt : ‖w-p‖ < 1/(|B|+1) := by simpa only [mem_ball,dist_eq_norm] using hwB
    have hbig : |B|+1 < ‖(w-p)⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ (by positivity) hne).mpr (by simpa [one_div] using hlt)
    linarith [hB _ hwO.2,le_abs_self B]
  have hsub : closure O ∩ K ⊆ O := by
    rintro w ⟨hwC,hwK⟩
    have hwp : w≠p := fun e => hpO (e ▸ hwC)
    have hF : (w-p)⁻¹ ∈ F := inv_mem_complement hwK hwp
    have hCV' : (w-p)⁻¹ ∈ closure V := by
      have hcont : ContinuousAt (fun w : ℂ => (w-p)⁻¹) w :=
        (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hwp)
      have hpre : (fun w : ℂ => (w-p)⁻¹) ⁻¹' closure V ∈ 𝓝[O] w := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact subset_closure hy.2
      haveI : (𝓝[O] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hwC
      exact isClosed_closure.mem_of_tendsto
        (hcont.continuousWithinAt) hpre
    have hVV : (w-p)⁻¹∈V := by
      by_contra h
      have hfr : (w-p)⁻¹ ∈ frontier V := ⟨hCV',by simpa [hVo.interior_eq] using h⟩
      exact disjoint_left.mp hVF hfr hF
    exact ⟨hwp,hVV⟩
  have hKO := hconn.subset_of_closure_inter_subset hO ⟨z,hzK,hzp,hzV⟩ hsub
  exact ((hKO hp).1) rfl

theorem inverted_simplyConnected {K : Set ℂ} (hK : IsCompact K)
    (hconn : IsPreconnected K) (hFull : IsPreconnected Kᶜ)
    {p : ℂ} (hp : p∈K) : IsSimplyConnected (invertedExterior K p) := by
  refine TauCeti.isSimplyConnected_of_filledHull_subset (invertedExterior_open hK p)
    (inverted_connected hK hp hFull) fun x hx => ?_
  by_contra hn
  exact all_complement_components_unbounded hK hconn hp hn (TauCeti.mem_filledHull_iff.mp hx)

/-- The normalized inversion domain is proper as soon as K contains
a distinct point q≠p, even if p lies on its fractal frontier. -/
theorem inverted_proper {K : Set ℂ} (hn : K.Nontrivial) {p : ℂ} (hp : p∈K) :
    invertedExterior K p ≠ univ := by
  obtain ⟨q,hq,hqp⟩ := Set.Nontrivial.exists_ne hn p
  intro e
  have h := inv_mem_complement hq hqp
  rw [e] at h
  exact h (mem_univ _)

end GeneralMultibrot.CanonicalFullContinuum
