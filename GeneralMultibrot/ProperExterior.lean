module

public import GeneralMultibrot.PowerCovering
public import GeneralMultibrot.ParameterPotentialTopology
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! Proper holomorphic exterior maps, general-degree independent.
Adapted from KaarelKurik/mandelbrot-mlc MLC/BoettP.lean, commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
The local analytic normal form below is proved from Mathlib, avoiding
external local-degree assumptions. -/

open Set Filter Topology Metric Complex

namespace GeneralMultibrot.ProperExterior
open GeneralMultibrot.PowerCovering
variable {F : ℂ → ℂ} {U : Set ℂ}

set_option maxHeartbeats 800000

/-- a map with compact level sets is nowhere locally constant -/
lemma not_const (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hm : MapsTo F U {w | 1 < ‖w‖}) (hK : ∀ a b : ℝ, 1 < a → IsCompact (U ∩ {c | a ≤ ‖F c‖ ∧ ‖F c‖ ≤ b})) {c : ℂ} (hc : c ∈ U) :
    ∀ᶠ z in 𝓝[≠] c, F z ≠ F c := by
  refine (((hF.analyticAt (hU.mem_nhds hc)).eventually_eq_or_eventually_ne analyticAt_const).resolve_left fun h0 => ?_)
  set A := {x | ∀ᶠ z in 𝓝 x, F z = F c ∧ z ∈ U}
  have hA0 : c ∈ A := h0.and (hU.mem_nhds hc)
  have hAK : A ⊆ U ∩ {z | ‖F c‖ ≤ ‖F z‖ ∧ ‖F z‖ ≤ ‖F c‖} := fun x hx => by
    obtain ⟨h1, h2⟩ := hx.self_of_nhds
    exact ⟨h2, by rw [mem_ofPred_eq, h1]; exact ⟨le_rfl, le_rfl⟩⟩
  have hKc := hK ‖F c‖ ‖F c‖ (hm hc)
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  have hAc : IsClosed A := isClosed_of_closure_subset fun x hx => by
    by_contra hxA
    have hxU := (closure_minimal hAK hKc.isClosed hx).1
    have h1 : ∃ᶠ z in 𝓝[≠] x, F z = F c := by
      have h2 : ∃ᶠ z in 𝓝 x, z ∈ A := mem_closure_iff_frequently.1 hx
      rw [frequently_nhdsWithin_iff]
      exact h2.mono fun z hz => ⟨hz.self_of_nhds.1, fun e => hxA (by rw [← mem_singleton_iff.1 e]; exact hz)⟩
    have h3 := (((hF.analyticAt (hU.mem_nhds hxU)).eventually_eq_or_eventually_ne (analyticAt_const (v := F c))).resolve_right fun h4 => h1 h4)
    exact hxA (h3.and (hU.mem_nhds hxU))
  have h1 : A = univ := (isClopen_iff.1 ⟨hAc, hAo⟩).resolve_left (nonempty_iff_ne_empty.1 ⟨c, hA0⟩)
  have h2 : Bornology.IsBounded (univ : Set ℂ) := by rw [← h1]; exact hKc.isBounded.subset hAK
  exact NormedSpace.unbounded_univ ℂ ℂ h2

/-- True local normal form, without assuming a local degree theorem. -/
theorem local_normal_form {c : ℂ} (hf : AnalyticAt ℂ F c)
    (hne : ∀ᶠ z in 𝓝[≠] c, F z ≠ F c) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : ℂ, a ≠ 0 ∧ ∃ H : ℂ → ℂ,
      H c = 0 ∧ HasStrictDerivAt H 1 c ∧
      ∀ᶠ z in 𝓝 c, F z - F c = a * H z ^ n := by
  have hA : AnalyticAt ℂ (fun z => F z - F c) c := hf.sub analyticAt_const
  have hn : ¬ ∀ᶠ z in 𝓝 c, F z - F c = 0 := by
    intro h
    obtain ⟨z,hz,he⟩ := (hne.and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact hz (sub_eq_zero.mp he)
  obtain ⟨n,g,hg,hg0,he⟩ := hA.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hn
  have hn0 : 0 < n := by
    by_contra! h
    have e := he.self_of_nhds
    have hn1 : n = 0 := by omega
    simp [hn1] at e
    exact hg0 e.symm
  let L : ℂ → ℂ := fun z => Complex.log (g z / g c) / (n:ℂ)
  let H : ℂ → ℂ := fun z => (z-c) * Complex.exp (L z)
  have hL0 : L c = 0 := by simp [L,hg0]
  have hLa : AnalyticAt ℂ L c := by
    have ha := (hg.div_const (c := g c)).clog (by simp [hg0])
    exact ha.div_const
  have hh : HasStrictDerivAt H 1 c := by
    have hh0 : HasStrictDerivAt (fun z : ℂ => z-c) 1 c := (hasStrictDerivAt_id c).sub_const c
    have hEa := (analyticAt_cexp.comp hLa).hasStrictDerivAt
    have e := hh0.mul hEa
    simpa [H,hL0,Function.comp_def,Pi.mul_def] using e
  refine ⟨n, hn0, g c, hg0,H,by simp [H],hh,?_⟩
  have hg_ne : ∀ᶠ z in 𝓝 c, g z ≠ 0 :=
    hg.continuousAt.eventually_ne hg0
  filter_upwards [he,hg_ne] with z hz hzg
  rw [smul_eq_mul] at hz
  rw [hz]
  simp only [H,mul_pow,← Complex.exp_nat_mul]
  have e : (n:ℂ) * L z = Complex.log (g z / g c) := by
    unfold L
    field_simp [show (n:ℂ) ≠ 0 by exact_mod_cast hn0.ne']
  rw [e,Complex.exp_log (div_ne_zero hzg hg0)]
  field_simp [hg0]

/-- Locally injective or every sufficiently close noncentral value has two
distinct preimages in a prescribed neighbourhood. -/
theorem local_inj_or_two {c : ℂ} (hf : AnalyticAt ℂ F c)
    (hne : ∀ᶠ z in 𝓝[≠] c, F z ≠ F c) (hU : U ∈ 𝓝 c) :
    (∃ V ∈ 𝓝 c, InjOn F V) ∨
      ∃ δ > 0, ∀ w : ℂ, w ≠ F c → ‖w-F c‖ < δ →
      ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ F a = w ∧ F b = w := by
  obtain ⟨n,hn,a,ha,H,hH0,hH,e⟩ := local_normal_form hf hne
  have hn1 : (1:ℂ) ≠ 0 := one_ne_zero
  have hleft := hH.eventually_left_inverse hn1
  let V := {z | F z - F c = a * H z ^ n} ∩ U
  have hV : V ∈ 𝓝 c := e.and hU
  by_cases hn_eq : n = 1
  · left
    refine ⟨V ∩ {z | hH.localInverse H 1 c hn1 (H z) = z},inter_mem hV hleft,?_⟩
    intro x hx y hy hxy
    have h1 : F x - F c = a * H x ^ n := hx.1.1
    have h2 : F y - F c = a * H y ^ n := hy.1.1
    rw [hn_eq,pow_one] at h1 h2
    have h3 : H x = H y := mul_left_cancel₀ ha (h1.symm.trans (by rw [hxy,h2]))
    exact hx.2.symm.trans ((congrArg _ h3).trans hy.2)
  · right
    have hmap : map H (𝓝 c) = 𝓝 0 := by rw [hH.map_nhds_eq hn1,hH0]
    have hi : H '' V ∈ 𝓝 (0:ℂ) := by rw [← hmap]; exact image_mem_map hV
    obtain ⟨ρ,hρ,hρV⟩ := Metric.mem_nhds_iff.mp hi
    refine ⟨‖a‖ * ρ^n,by positivity,fun w hw hwδ => ?_⟩
    let v := (w-F c)/a
    have hv : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr hw) ha
    have hc : {z : ℂ | z ^ n = v}.ncard = n := by
      change Nat.card {z : ℂ // z^n=v} = n
      exact powerFiber_natCard n hn v hv
    have : Finite {z : ℂ | z^n=v} := (powerFiber_finite n hn v hv).to_subtype
    obtain ⟨p,hp,q,hq,hpq⟩ := Set.one_lt_ncard_iff_nontrivial.mp (show 1 < {z : ℂ | z^n=v}.ncard by rw [hc]; omega)
    have hb : ∀ z : ℂ, z^n=v → z ∈ ball 0 ρ := by
      intro z hz
      rw [mem_ball_zero_iff]
      by_contra! h
      have h1 : ρ^n ≤ ‖z‖^n := pow_le_pow_left₀ hρ.le h _
      have h2 : ‖z‖^n = ‖w-F c‖/‖a‖ := by rw [← norm_pow,hz]; exact norm_div _ _
      rw [h2] at h1
      have hA : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have := (le_div_iff₀ hA).mp h1
      nlinarith
    obtain ⟨x,hx,hxp⟩ := hρV (hb p hp)
    obtain ⟨y,hy,hyq⟩ := hρV (hb q hq)
    refine ⟨x,hx.2,y,hy.2,fun h => hpq (hxp.symm.trans (h ▸ hyq)),?_,?_⟩
    · have e1 : F x - F c = a * H x ^ n := hx.1
      rw [hxp,show p^n=v from hp] at e1
      unfold v at e1
      have heq : a * ((w-F c)/a) = w-F c := by field_simp
      exact (sub_left_inj.1 (e1.trans heq))
    · have e1 : F y - F c = a * H y ^ n := hy.1
      rw [hyq,show q^n=v from hq] at e1
      unfold v at e1
      have heq : a * ((w-F c)/a) = w-F c := by field_simp
      exact (sub_left_inj.1 (e1.trans heq))

/-- **Proper holomorphic maps to the exterior of the disk that are injective near `∞` are bijective.** -/
theorem bijOn_of_proper (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hm : MapsTo F U {w | 1 < ‖w‖}) (hK : ∀ a b : ℝ, 1 < a → IsCompact (U ∩ {c | a ≤ ‖F c‖ ∧ ‖F c‖ ≤ b})) (hne : U.Nonempty)
    (hinf : ∃ R : ℝ, InjOn F (U ∩ {c | R < ‖F c‖})) : BijOn F U {w | 1 < ‖w‖} := by
  have han : ∀ c ∈ U, AnalyticAt ℂ F c := fun c hc => hF.analyticAt (hU.mem_nhds hc)
  have hnc : ∀ c ∈ U, ∀ᶠ z in 𝓝[≠] c, F z ≠ F c := fun c hc => not_const hU hF hm hK hc
  have hop : ∀ c ∈ U, 𝓝 (F c) ≤ map F (𝓝 c) := fun c hc => (han c hc).eventually_constant_or_nhds_le_map_nhds.resolve_left fun h => by
    obtain ⟨z, h1, h2⟩ := ((hnc c hc).and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact h1 h2
  refine ⟨hm, ?_, ?_⟩
  · -- injectivity
    obtain ⟨R, hR⟩ := hinf
    by_contra hcon
    set T := {t : ℝ | ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ F a = F b ∧ ‖F a‖ = t}
    have hT0 : T.Nonempty := by
      unfold InjOn at hcon; push Not at hcon
      obtain ⟨a, ha, b, hb, h1, h2⟩ := hcon
      exact ⟨_, a, ha, b, hb, h2, h1, rfl⟩
    have hTb : BddAbove T := ⟨R, by
      rintro _ ⟨a, ha, b, hb, h1, h2, rfl⟩
      by_contra! h3
      exact h1 (hR ⟨ha, h3⟩ ⟨hb, by rw [mem_ofPred_eq, ← h2]; exact h3⟩ h2)⟩
    obtain ⟨u, hu, hut, huT⟩ := exists_seq_tendsto_sSup hT0 hTb
    choose a ha b hb hab he hn using huT
    set t := sSup T
    have h1 : 1 < u 0 := by rw [← hn 0]; exact hm (ha 0)
    have hKc := hK (u 0) t h1
    have haK : ∀ n, (a n, b n) ∈ (U ∩ {c | u 0 ≤ ‖F c‖ ∧ ‖F c‖ ≤ t}) ×ˢ (U ∩ {c | u 0 ≤ ‖F c‖ ∧ ‖F c‖ ≤ t}) := fun n => by
      have h2 : u 0 ≤ ‖F (a n)‖ ∧ ‖F (a n)‖ ≤ t := by
        rw [hn n]; exact ⟨hu (Nat.zero_le n), le_csSup hTb ⟨a n, ha n, b n, hb n, hab n, he n, hn n⟩⟩
      exact ⟨⟨ha n, h2⟩, ⟨hb n, by rw [mem_ofPred_eq, ← he n]; exact h2⟩⟩
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, φ, hφ, hlim⟩ := (hKc.prod hKc).tendsto_subseq haK
    have lx : Tendsto (fun n => a (φ n)) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
    have ly : Tendsto (fun n => b (φ n)) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlim
    have fx := (han x hx.1).continuousAt.tendsto.comp lx
    have fy := (han y hy.1).continuousAt.tendsto.comp ly
    have hxy : F x = F y := tendsto_nhds_unique fx (fy.congr fun n => (he (φ n)).symm)
    have hxt : ‖F x‖ = t := tendsto_nhds_unique fx.norm ((hut.comp hφ.tendsto_atTop).congr fun n => (hn (φ n)).symm)
    have hF0 : F x ≠ 0 := norm_pos_iff.1 (one_pos.trans (hm hx.1))
    -- values with a larger modulus
    have hw : Tendsto (fun η : ℝ => F x * ((1 + η : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (F x)) := by
      have h2 : Continuous fun η : ℝ => F x * ((1 + η : ℝ) : ℂ) := by fun_prop
      have h3 := h2.tendsto 0
      simp only [add_zero, ofReal_one, mul_one] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hwt : ∀ᶠ η : ℝ in 𝓝[>] 0, t < ‖F x * ((1 + η : ℝ) : ℂ)‖ := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hη : 0 < η := hη
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith), hxt]
      have : 0 < t := by rw [← hxt]; exact norm_pos_iff.2 hF0
      nlinarith
    have hfin : ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ F p = F x * ((1 + η : ℝ) : ℂ) ∧ F q = F x * ((1 + η : ℝ) : ℂ) := by
      by_cases e : x = y
      · -- one critical point
        subst e
        obtain h | ⟨δ,hδ,h2⟩ := local_inj_or_two (han x hx.1) (hnc x hx.1) (hU.mem_nhds hx.1)
        · obtain ⟨V,hV,hi⟩ := h
          obtain ⟨n,h2,h3⟩ := ((lx.eventually_mem hV).and (ly.eventually_mem hV)).exists
          exact (hab (φ n) (hi h2 h3 (he (φ n)))).elim
        · filter_upwards [hw.eventually (ball_mem_nhds _ hδ), hwt] with η h3 h4
          exact h2 _ (fun h5 => by rw [h5, hxt] at h4; exact lt_irrefl _ h4) (mem_ball_iff_norm.1 h3)
      · -- two points
        obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation e
        have h2 : F '' (A ∩ U) ∈ 𝓝 (F x) := hop x hx.1 (image_mem_map ((hA.inter hU).mem_nhds ⟨hxA, hx.1⟩))
        have h3 : F '' (B ∩ U) ∈ 𝓝 (F x) := by rw [hxy]; exact hop y hy.1 (image_mem_map ((hB.inter hU).mem_nhds ⟨hyB, hy.1⟩))
        filter_upwards [hw.eventually_mem h2, hw.eventually_mem h3] with η ⟨p, hp, h4⟩ ⟨q, hq, h5⟩
        exact ⟨p, hp.2, q, hq.2, fun h => Set.disjoint_left.1 hAB hp.1 (h ▸ hq.1), h4, h5⟩
    obtain ⟨η, h2, p, hp, q, hq, h3, h4, h5⟩ := (hwt.and hfin).exists
    exact absurd (le_csSup hTb ⟨p, hp, q, hq, h3, h4.trans h5.symm, congrArg norm h4⟩) (not_le.2 h2)
  · -- surjectivity
    have hio : IsOpen (F '' U) := isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨c, hc, rfl⟩; exact hop c hc (image_mem_map (hU.mem_nhds hc)))
    have hconn : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
      have h1 : {w : ℂ | 1 < ‖w‖} = exp '' {s : ℂ | 0 < s.re} := by
        ext w
        constructor
        · intro hw
          have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
          exact ⟨log w, by rw [mem_ofPred_eq, log_re]; exact Real.log_pos hw, exp_log h0⟩
        · rintro ⟨s, hs, rfl⟩
          rw [mem_ofPred_eq, norm_exp]; exact Real.one_lt_exp_iff.2 hs
      rw [h1]; exact (convex_halfSpace_re_gt 0).isPreconnected.image _ continuous_exp.continuousOn
    obtain ⟨c₀, hc₀⟩ := hne
    refine hconn.subset_of_closure_inter_subset hio ⟨F c₀, hm hc₀, mem_image_of_mem F hc₀⟩ ?_
    rintro w ⟨hw, hw1⟩
    have hw1 : 1 < ‖w‖ := hw1
    set K := U ∩ {c | (1 + ‖w‖) / 2 ≤ ‖F c‖ ∧ ‖F c‖ ≤ ‖w‖ + 1}
    have hKi : IsClosed (F '' K) := ((hK _ _ (by linarith)).image_of_continuousOn (hF.continuousOn.mono inter_subset_left)).isClosed
    have h1 : w ∈ closure (F '' K) := by
      refine mem_closure_iff_frequently.2 ?_
      have h2 := mem_closure_iff_frequently.1 hw
      have h3 : ∀ᶠ z : ℂ in 𝓝 w, (1 + ‖w‖) / 2 < ‖z‖ ∧ ‖z‖ < ‖w‖ + 1 :=
        (continuous_norm.tendsto w).eventually ((lt_mem_nhds (by linarith)).and (gt_mem_nhds (by linarith)))
      refine (h2.and_eventually h3).mono ?_
      rintro _ ⟨⟨c, hc, rfl⟩, h4, h5⟩
      exact ⟨c, ⟨hc, h4.le, h5.le⟩, rfl⟩
    rw [hKi.closure_eq] at h1
    exact image_mono inter_subset_left h1


/-- An injective holomorphic map has nonzero derivative, proved using actual
polynomial root counts and the local analytic normal form. -/
theorem deriv_ne_zero_of_injOn (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hi : InjOn F U) {c : ℂ} (hc : c ∈ U) : deriv F c ≠ 0 := by
  have hf := hF.analyticAt (hU.mem_nhds hc)
  have hn : ∀ᶠ z in 𝓝[≠] c,F z ≠ F c := by
    filter_upwards [(show ∀ᶠ z in 𝓝 c, z ∈ U from hU.mem_nhds hc).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzc
    exact fun he => hzc (hi hz hc he)
  obtain ⟨n,hn0,a,ha,H,hH0,hH,e⟩ := local_normal_form hf hn
  have hloc : ∀ᶠ z in 𝓝 c, F z = F c + a*H z^n := e.mono fun z hz => by linear_combination hz
  have hD := (((hH.hasDerivAt.pow n).const_mul a).const_add (F c))
  have hD' := hD.congr_of_eventuallyEq hloc
  rw [hD'.deriv]
  have h1 : n = 1 := by
    by_contra hn1
    have hmap : map H (𝓝 c) = 𝓝 0 := by rw [hH.map_nhds_eq one_ne_zero,hH0]
    let V := {z | F z - F c = a * H z ^ n} ∩ U
    have hV : V ∈ 𝓝 c := e.and (hU.mem_nhds hc)
    have hiV : H '' V ∈ 𝓝 (0:ℂ) := by rw [← hmap]; exact image_mem_map hV
    obtain ⟨ρ,hρ,hρV⟩ := Metric.mem_nhds_iff.mp hiV
    let v : ℂ := (ρ/2 : ℝ)^n
    have hv : v ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr (by positivity))
    have hcard : {z : ℂ | z^n=v}.ncard = n := powerFiber_natCard n hn0 v hv
    have : Finite {z : ℂ | z^n=v} := (powerFiber_finite n hn0 v hv).to_subtype
    obtain ⟨p,hp,q,hq,hpq⟩ := Set.one_lt_ncard_iff_nontrivial.mp (show 1 < {z : ℂ | z^n=v}.ncard by rw [hcard]; omega)
    have hb : ∀ z : ℂ, z^n=v → z ∈ ball 0 ρ := by
      intro z hz
      rw [mem_ball_zero_iff]
      by_contra! h
      have hlt : (ρ/2)^n < ‖z‖^n := pow_lt_pow_left₀ (by linarith) (by positivity) hn0.ne'
      rw [← norm_pow,hz] at hlt
      have hnv : ‖v‖ = (ρ/2)^n := by simp [v,norm_pow,Real.norm_of_nonneg hρ.le]
      linarith
    obtain ⟨x,hx,hxp⟩ := hρV (hb p hp)
    obtain ⟨y,hy,hyq⟩ := hρV (hb q hq)
    have e1 : F x - F c = a * H x ^ n := hx.1
    have e2 : F y - F c = a * H y ^ n := hy.1
    rw [hxp,show p^n=v from hp] at e1
    rw [hyq,show q^n=v from hq] at e2
    have hxy := hi hx.2 hy.2 (sub_left_inj.mp (e1.trans e2.symm))
    exact hpq (hxp.symm.trans (hxy ▸ hyq))
  simp [h1,hH0,ha]

/-- The proper exterior chart is an open partial homeomorphism on its
actual domain, not just a set-theoretic bijection. -/
noncomputable def homeomorph_of_proper (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hm : MapsTo F U {w | 1 < ‖w‖})
    (hK : ∀ a b : ℝ, 1 < a → IsCompact (U ∩ {c | a ≤ ‖F c‖ ∧ ‖F c‖ ≤ b}))
    (hne : U.Nonempty)
    (hinf : ∃ R : ℝ, InjOn F (U ∩ {c | R < ‖F c‖})) :
    OpenPartialHomeomorph ℂ ℂ := by
  let e := (bijOn_of_proper hU hF hm hK hne hinf).toPartialEquiv F U {w | 1 < ‖w‖}
  have hOp : IsOpenMap (U.domRestrict F) := by
    intro S hS
    have hS' := hU.isOpenMap_subtype_val S hS
    have eq : (U.domRestrict F) '' S = F '' ((Subtype.val : U → ℂ) '' S) := by
      rw [image_image]; rfl
    rw [eq]
    apply isOpen_iff_mem_nhds.2
    rintro _ ⟨c,hc,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hc
    have hn := not_const hU hF hm hK x.property
    have hmap := ((hF.analyticAt (hU.mem_nhds x.property)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun h => by
      obtain ⟨z,h1,h2⟩ := (hn.and (h.filter_mono nhdsWithin_le_nhds)).exists
      exact h1 h2))
    exact hmap (image_mem_map (hS'.mem_nhds ⟨x,hx,rfl⟩))
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict e hF.continuousOn hOp hU


/-- The analytic parameter chart, once constructed on the actual exterior
with its genuine Green identity and normalization, yields a bijection and
connectedness of the actual Multibrot set. -/
theorem parameter_chart_bij_and_connected {d : ℕ} (hd : 2 ≤ d) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (multibrotSet d)ᶜ)
    (hG : ∀ c ∉ multibrotSet d, ‖F c‖ = Real.exp ((d:ℝ)*greenPotential d c 0))
    (hinf : ∃ R : ℝ, InjOn F ({c : ℂ | R < ‖c‖})) :
    BijOn F (multibrotSet d)ᶜ {w : ℂ | 1 < ‖w‖} ∧
      IsConnected (multibrotSet d) := by
  let U := (multibrotSet d)ᶜ
  let W : Set ℂ := {w | 1 < ‖w‖}
  let G := fun c : ℂ => greenPotential d c 0
  have hU : IsOpen U := (isClosed_multibrotSet d).isOpen_compl
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hGcont : Continuous G := continuous_parameterPotential d hd
  have hE : Continuous fun c : ℂ => Real.exp ((d:ℝ)*G c) :=
    Real.continuous_exp.comp (continuous_const.mul hGcont)
  have hmap : MapsTo F U W := by
    intro c hc
    change 1 < ‖F c‖
    rw [hG c hc,Real.one_lt_exp_iff]
    exact mul_pos hdpos (greenPotential_pos_of_not_mem hd hc)
  have hK : ∀ a b : ℝ,1<a → IsCompact (U ∩ {c | a ≤ ‖F c‖ ∧ ‖F c‖ ≤ b}) := by
    intro a b ha
    have e : U ∩ {c | a ≤ ‖F c‖ ∧ ‖F c‖ ≤ b} =
        {c | a ≤ Real.exp ((d:ℝ)*G c) ∧ Real.exp ((d:ℝ)*G c) ≤ b} := by
      ext c
      constructor
      · rintro ⟨hc,hbd⟩
        change a ≤ ‖F c‖ ∧ ‖F c‖ ≤ b at hbd
        rwa [hG c hc] at hbd
      · intro hc
        change a ≤ Real.exp ((d:ℝ)*G c) ∧ Real.exp ((d:ℝ)*G c) ≤ b at hc
        have hu : c ∈ U := by
          by_contra hn
          have hm : c ∈ multibrotSet d := by simpa [U] using hn
          have h0 : G c = 0 := greenPotential_zero_of_mem hd hm
          rw [h0,mul_zero,Real.exp_zero] at hc
          linarith [hc.1]
        exact ⟨hu,by simpa only [mem_ofPred_eq,hG c hu] using hc⟩
    rw [e]
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const hE).inter (isClosed_le hE continuous_const)) ?_
    apply (isBounded_parameterPotential_sublevel hd (b / (d:ℝ))).subset
    intro c hc
    change G c ≤ b / (d:ℝ)
    change a ≤ Real.exp ((d:ℝ)*G c) ∧ Real.exp ((d:ℝ)*G c) ≤ b at hc
    have he := Real.add_one_le_exp ((d:ℝ)*G c)
    apply (le_div_iff₀ hdpos).2
    linarith [hc.2,he]
  have hne : U.Nonempty := ⟨3,fun hc => by have hh := mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hc); norm_num at hh⟩
  have hinf' : ∃ R : ℝ,InjOn F (U ∩ {c | R < ‖F c‖}) := by
    obtain ⟨R,hR⟩ := hinf
    obtain ⟨m,hm⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image hE.continuousOn
    refine ⟨m,fun c hc c' hc' he => hR ?_ ?_ he⟩
    · change R < ‖c‖
      by_contra! h
      have h1 := hm ⟨c,mem_closedBall_zero_iff.2 h,rfl⟩
      have h2 : m < ‖F c‖ := hc.2
      rw [hG c hc.1] at h2
      exact (not_lt_of_ge h1 h2)
    · change R < ‖c'‖
      by_contra! h
      have h1 := hm ⟨c',mem_closedBall_zero_iff.2 h,rfl⟩
      have h2 : m < ‖F c'‖ := hc'.2
      rw [hG c' hc'.1] at h2
      exact (not_lt_of_ge h1 h2)
  have hbij := bijOn_of_proper hU hF hmap hK hne hinf'
  refine ⟨hbij,connected_multibrotSet_of_parameter_levels hd (fun t ht => ?_)⟩
  let e := homeomorph_of_proper hU hF hmap hK hne hinf'
  have eU : e.source = U := rfl
  have eW : e.target = W := rfl
  have eF : ∀ c : ℂ, e c = F c := fun _ => rfl
  let S := sphere (0:ℂ) (Real.exp ((d:ℝ)*t))
  have hs : S ⊆ W := by
    intro w hw
    change 1 < ‖w‖
    have hw' : ‖w‖ = Real.exp ((d:ℝ)*t) := by simpa [S,mem_sphere,dist_zero_right] using hw
    rw [hw',Real.one_lt_exp_iff]
    exact mul_pos hdpos ht
  have hS : IsPreconnected S := isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _
  have him := hS.image e.symm (e.symm.continuousOn.mono (by rw [e.symm_source,eW]; exact hs))
  have eq : {c | G c = t} = e.symm '' S := by
    ext c
    constructor
    · intro hc
      have hcu : c ∈ U := by
        by_contra hn
        have hm : c ∈ multibrotSet d := by simpa [U] using hn
        have h0 : G c = 0 := greenPotential_zero_of_mem hd hm
        exact ht.ne' (hc.symm.trans h0)
      have hcs : e c ∈ S := by
        rw [eF]
        change greenPotential d c 0 = t at hc
        rw [show S = sphere (0:ℂ) (Real.exp ((d:ℝ)*t)) from rfl,mem_sphere,dist_zero_right,hG c hcu,hc]
      exact ⟨e c,hcs,e.left_inv (by rw [eU]; exact hcu)⟩
    · rintro ⟨w,hw,rfl⟩
      have hwW : w ∈ e.target := by rw [eW]; exact hs hw
      have hcu : e.symm w ∈ U := by rw [← eU]; exact e.map_target hwW
      have hnorm : ‖F (e.symm w)‖ = Real.exp ((d:ℝ)*t) := by
        rw [← eF,e.right_inv hwW]
        simpa [S,mem_sphere,dist_zero_right] using hw
      rw [hG _ hcu,Real.exp_eq_exp] at hnorm
      change G (e.symm w) = t
      exact mul_left_cancel₀ hdpos.ne' hnorm
  change IsPreconnected {c | G c = t}
  rw [eq]
  exact him

end GeneralMultibrot.ProperExterior
