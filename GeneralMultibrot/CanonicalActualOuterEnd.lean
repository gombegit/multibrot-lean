/-
Private general-degree Multibrot.
Actual outer universal annular chart, low/onto exhaustion and +1
derivative turn for a bounded simply connected outer domain with a
genuine compact full marked inner continuum. The transformation uses the
ordinary normalized exterior of the marked hole; no LC is assumed.
-/
module
public import GeneralMultibrot.CanonicalOuterTransformed
public import GeneralMultibrot.CanonicalBoundedDomainCover
public import GeneralMultibrot.CanonicalPhysicalOuterTurn
public import GeneralMultibrot.CanonicalOuterWinding

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalCoreArea (Turn outerF outer_turn_of_physical_marking)
open GeneralMultibrot.CanonicalIdeal (AF)
open GeneralMultibrot.ExteriorWinding (exterior)

/-- Genuine global outer annular end of the actual finite-holed domain
U minus G, with no assumed strip geometry. K is one of the inner holes. -/
theorem actual_outer_end {U K G : Set ℂ} (hU : IsOpen U) (hUb : IsBounded U)
    (hUs : IsSimplyConnected U) (hK : IsCompact K) (hKc : IsPreconnected K)
    (hKfull : IsPreconnected Kᶜ) (hKn : K.Nontrivial)
    (hG : IsCompact G) (hKG : K⊆G) (hGU : G⊆U)
    (hYc : IsPreconnected (U\G)) (hYne : (U\G).Nonempty) :
    ∃ P h, AF (U\G) (outerF U) P h ∧
      (∀ t>0, ∃ O∈outerF U,O∩(U\G)⊆P '' S (min t h)) ∧ Turn P h 1 := by
  let Y := U\G
  have hY : IsOpen Y := hU.sdiff hG.isClosed
  have hYK : Y⊆Kᶜ := fun z hz hk=>hz.2 (hKG hk)
  have hYU : Y⊆U := sdiff_subset
  have hKU : K⊆U := hKG.trans hGU
  have hUc := hUs.isPathConnected.isConnected.isPreconnected
  have hUfull := bounded_simplyConnected_full hU hUs hUb
  obtain ⟨φ,θ,E⟩ := exterior_pair_exists hK hKc hKfull hKn
  let N := outerCore U φ
  let V := sigma θ '' Y
  obtain ⟨hN,hNc,hNf,hNn,hN0⟩ :=
    E.outer_core_geometry hU hUb hUc hUfull hK.isClosed hKU
  have hVD : V⊆diskMinusZero := fun v hv=>by
    obtain ⟨z,hz,rfl⟩ := hv
    exact E.sigma_maps (hYK hz)
  have hτV : MapsTo (tau φ) V Y := fun v hv=>by
    obtain ⟨z,hz,rfl⟩ := hv
    rw [E.tau_sigma z (hYK hz)]
    exact hz
  have hσY : MapsTo (sigma θ) Y V := fun z hz=>⟨z,hz,rfl⟩
  have hVi : ∀ v∈diskMinusZero,tau φ v∈Y → v∈V := fun v hv h=>
    ⟨tau φ v,h,E.sigma_tau v hv⟩
  have hVe : V = diskMinusZero ∩ (tau φ)⁻¹' Y := by
    ext v
    exact ⟨fun hv=>⟨hVD hv,hτV hv⟩,fun hv=>hVi v hv.1 hv.2⟩
  have hVo : IsOpen V := by
    rw [hVe]
    exact E.tau_diff.continuousOn.isOpen_inter_preimage diskMinusZero_open hY
  have hVb : IsBounded V := isBounded_ball.subset (hVD.trans sdiff_subset)
  have hVc : IsPreconnected V := hYc.image _ (E.sigma_diff.continuousOn.mono hYK)
  have hVne : V.Nonempty := hYne.image _
  have hVN : V⊆Nᶜ := fun v hv hN =>
    (hN.2.resolve_left (hVD hv).2) ((hτV hv).1)
  let O₀ : Set ℂ := {v | ‖v‖<1 ∧ (v=0 ∨ tau φ v∉G)}
  have hO₀ : IsOpen O₀ := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    have hn : ∀ᶠ w in 𝓝 v, ‖w‖<1 :=
      continuous_norm.continuousAt.eventually_lt_const hv.1
    by_cases h0 : v=0
    · subst h0
      have h1 : ∀ᶠ w in 𝓝[≠] (0:ℂ), tau φ w∉G :=
        E.tau_near_zero.eventually (Bornology.isBounded_def.mp hG.isBounded)
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [hn,h1] with w hw h2
      exact ⟨hw,or_iff_not_imp_left.mpr h2⟩
    · have hvD : v∈diskMinusZero := ⟨mem_ball_zero_iff.mpr hv.1,h0⟩
      have h1 : ContinuousAt (tau φ) v :=
        E.tau_diff.continuousOn.continuousAt (diskMinusZero_open.mem_nhds hvD)
      filter_upwards [hn,h1.eventually_mem (hG.isClosed.isOpen_compl.mem_nhds (hv.2.resolve_left h0))]
        with w hw h2
      exact ⟨hw,Or.inr h2⟩
  have hNO : N⊆O₀ := fun v hv=>⟨hv.1,hv.2.imp id (fun h=>fun he=>h (hGU he))⟩
  have hOV : O₀\N⊆V := fun v hv=>by
    have h0 : v≠0 := fun e=>hv.2 ⟨hv.1.1,Or.inl e⟩
    have hU' : tau φ v∈U := by by_contra h; exact hv.2 ⟨hv.1.1,Or.inr h⟩
    exact hVi v ⟨mem_ball_zero_iff.mpr hv.1.1,h0⟩ ⟨hU',hv.1.2.resolve_left h0⟩
  obtain ⟨v₀,hv₀⟩ := hVne
  obtain ⟨p,A,_,ps⟩ := bounded_cover hVo hVb hVc hv₀
  obtain ⟨φ',θ',E'⟩ := exterior_pair_exists hN hNc hNf hNn
  obtain ⟨ρ,C⟩ := physical_inner_collar E' hVN hVb ⟨O₀,hO₀,hNO,hOV⟩
  obtain ⟨R,h,W⟩ := exists_universal_end hVo A ps C
  let P : ℂ→ℂ := fun z=>tau φ (R z)
  have hRm : MapsTo R (S h) V := W.af.maps
  have Pm : MapsTo P (S h) Y := hτV.comp hRm
  have Pd : DifferentiableOn ℂ P (S h) :=
    E.tau_diff.comp W.af.diff (fun _ hz=>hVD (hRm hz))
  have Pder : ∀ z∈S h,deriv P z≠0 := fun z hz=>by
    rw [show P = tau φ ∘ R from rfl,deriv_comp z
      (E.tau_diff.differentiableAt (diskMinusZero_open.mem_nhds (hVD (hRm hz))))
      (W.af.diff.differentiableAt ((isOpen_S h).mem_nhds hz))]
    exact mul_ne_zero (E.tau_deriv_ne _ (hVD (hRm hz))) (W.af.deriv_ne z hz)
  have Pper : ∀ z∈S h,P (z+1)=P z := fun z hz => by
    change tau φ (R (z+1))=tau φ (R z)
    rw [W.af.period z hz]
  have Psurj : ∀ y∈Y,∃ z∈S h,P z=y := fun y hy=>by
    obtain ⟨z,hz,he⟩ := W.af.surj _ (hσY hy)
    refine ⟨z,hz,?_⟩
    change tau φ (R z)=y
    rw [he,E.tau_sigma y (hYK hy)]
  have Plift : ∀ C : Set ℂ,IsOpen C→Convex ℝ C → ∀ g : ℂ→ℂ,
    DifferentiableOn ℂ g C→MapsTo g C Y→∀ y₀∈C,∀ b∈S h,P b=g y₀ →
      ∃ L : ℂ→ℂ,DifferentiableOn ℂ L C ∧ MapsTo L C (S h) ∧
        (∀ y∈C,P (L y)=g y) ∧ L y₀=b := by
    intro C hCo hCc g' gd gm y₀ hy₀ b hb hPb
    have he : R b=sigma θ (g' y₀) := by
      rw [← hPb]
      exact (E.sigma_tau _ (hVD (hRm hb))).symm
    obtain ⟨L,Ld,Lm,Le,L0⟩ := W.af.lift C hCo hCc
      (fun z=>sigma θ (g' z)) ((E.sigma_diff.mono hYK).comp gd gm)
      (hσY.comp gm) y₀ hy₀ b hb he
    refine ⟨L,Ld,Lm,fun y hy=>?_,L0⟩
    change tau φ (R (L y))=g' y
    rw [Le y hy,E.tau_sigma _ (hYK (gm hy))]
  have PNj : ∃ ε>0,∀ z∈S h,∀ z'∈S h,z.im<ε→z'.im<ε→P z=P z'→∃ n : ℤ,z'=z+n := by
    obtain ⟨ε,hε,hi⟩ := W.af.inj
    refine ⟨ε,hε,fun z hz z' hz' h1 h2 e=>hi z hz z' hz' h1 h2 ?_⟩
    have he := congrArg (sigma θ) e
    change sigma θ (tau φ (R z))=sigma θ (tau φ (R z')) at he
    rwa [E.sigma_tau _ (hVD (hRm hz)),E.sigma_tau _ (hVD (hRm hz'))] at he
  have Plow : ∀ O∈outerF U,∃ ε>0,∀ z∈S h,z.im<ε→P z∈O := by
    rintro O ⟨Q,hQU,hQc,hQO⟩
    let O' : Set ℂ := interior {v | v∈V → tau φ v∉Q}
    have hNO' : N⊆O' := fun v hv=>by
      apply mem_interior_iff_mem_nhds.mpr
      by_cases h0 : v=0
      · subst h0
        have ht : ∀ᶠ w in 𝓝[≠] (0:ℂ), tau φ w∉Q :=
          E.tau_near_zero.eventually (Bornology.isBounded_def.mp hQc.isBounded)
        rw [eventually_nhdsWithin_iff] at ht
        filter_upwards [ht] with w hw
        exact fun h=>hw (hVD h).2
      · have hvD : v∈diskMinusZero := ⟨mem_ball_zero_iff.mpr hv.1,h0⟩
        have hq : tau φ v∉Q := fun h=> (hv.2.resolve_left h0) (hQU h)
        have hcont := E.tau_diff.continuousOn.continuousAt (diskMinusZero_open.mem_nhds hvD)
        filter_upwards [hcont.eventually_mem (hQc.isClosed.isOpen_compl.mem_nhds hq)]
          with w hw
        exact fun _=>hw
    obtain ⟨ε,hε,h⟩ := W.af.low O' (isOpen_interior.mem_nhdsSet.mpr hNO')
    exact ⟨ε,hε,fun z hz hz'=>hQO (interior_subset (h z hz hz') (hRm hz))⟩
  have AF' : AF Y (outerF U) P h :=
    ⟨W.af.h_pos,Pd,Pm,Pder,Pper,Psurj,Plift,Plow,PNj⟩
  have Ponto : ∀ t>0,∃ O∈outerF U,O∩Y⊆P '' S (min t h) := by
    intro t ht
    obtain ⟨O',hO',hOnto⟩ := W.onto t ht
    obtain ⟨O'',hO'',hNO'',hOsub⟩ := mem_nhdsSet_iff_exists.mp hO'
    obtain ⟨Q0,hQ0,hKQ0,hQ0U⟩ := exists_compact_between hK hU hKU
    obtain ⟨r,hr0,hr1,hnear⟩ := E.near_outer_circle isOpen_interior hKQ0
    let D := closedBall (0:ℂ) r \ O''
    have hDc : IsCompact D := (isCompact_closedBall _ _).inter_right hO''.isClosed_compl
    have hDD : D⊆diskMinusZero := fun v hv=>⟨mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hv.1).trans_lt hr1),
      fun e=>hv.2 (e.symm ▸ hNO'' hN0)⟩
    have hDU : MapsTo (tau φ) D U := fun v hv=>by
      by_contra he
      exact hv.2 (hNO'' ⟨mem_ball_zero_iff.mp (hDD hv).1,Or.inr he⟩)
    let Q1 := tau φ '' D
    have hQ1 : IsCompact Q1 := hDc.image_of_continuousOn (E.tau_diff.continuousOn.mono hDD)
    have hQ1U : Q1⊆U := by rintro _ ⟨v,hv,rfl⟩; exact hDU hv
    let Q := Q0∪Q1
    have hQU : Q⊆U := union_subset hQ0U hQ1U
    refine ⟨Qᶜ,⟨Q,hQU,hQ0.union hQ1,subset_rfl⟩,fun y hy=>?_⟩
    have hsy := hσY hy.2
    have hv := hVD hsy
    have hO : sigma θ y∈O'' := by
      by_contra h
      by_cases hn : r<‖sigma θ y‖
      · have e := hnear _ hv hn
        rw [E.tau_sigma _ (hYK hy.2)] at e
        exact hy.1 (Or.inl (interior_subset e))
      · have hD : sigma θ y∈D := ⟨mem_closedBall_zero_iff.mpr (not_lt.mp hn),h⟩
        exact hy.1 (Or.inr ⟨_,hD,E.tau_sigma _ (hYK hy.2)⟩)
    obtain ⟨w,hw,he⟩ := hOnto ⟨hOsub hO,hsy⟩
    refine ⟨w,hw,?_⟩
    change tau φ (R w)=y
    rw [he,E.tau_sigma _ (hYK hy.2)]
  obtain ⟨lamPrime,hlamPrime,hlim'⟩ := E'.phi_norm
  have hwR : ∀ y : ℝ,0<y→y<h→
      GeneralMultibrot.CanonicalWinding.wind (fun t : ℝ=>R (t+y*I)) 0 = -1 :=
    fun y hy hyh=>W.physical_winding (fun z hz=>E'.theta_maps (hVN hz))
      (fun z hz=>E'.right _ (hVN hz)) E'.phi_diff
      (fun w hw e=>E'.phi_maps hw (e ▸ hN0)) hlamPrime hlim' y hy hyh
  obtain ⟨a,ha⟩ := hKn.nonempty
  obtain ⟨lam,hlam,hlim⟩ := E.phi_norm
  have hwP : ∀ y : ℝ,0<y→y<h→
      GeneralMultibrot.CanonicalWinding.wind (fun t : ℝ=>P (t+y*I)) a = 1 := by
    intro y hy hyh
    exact outer_winding_transport W.af.h_pos W.af.diff W.af.period
      (fun z hz=>⟨mem_ball_zero_iff.mp (hVD (hRm hz)).1,(hVD (hRm hz)).2⟩)
      hwR E.phi_diff (fun w hw e=>E.phi_maps hw (e ▸ ha)) hlam hlim y hy hyh
  exact ⟨P,h,AF',Ponto,outer_turn_of_physical_marking hU hUs hYU AF' (hKU ha) hwP⟩

end GeneralMultibrot.CanonicalFullContinuum
