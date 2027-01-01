/-
Private general-degree Multibrot. Source: Kurik mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296, CoverA.lean conn_sdiff and
CanonL.lean pre_out/pre_union, Apache-2.0. Removing a full compact
continuum preserves connectedness of the actual surrounding domain,
using the genuine ordinary collar and no local connectivity.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
lemma ExteriorPair.conn_sdiff {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : ExteriorPair K φ Θ) (hK : IsClosed K) {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) (hKO : K ⊆ O) :
    IsPreconnected (O \ K) := by
  obtain ⟨ρ, hρ, hfar⟩ := X.low hO hKO
  have he : (1 : ℝ) < Real.exp ρ := Real.one_lt_exp_iff.2 hρ
  set A : Set ℂ := (fun ζ => φ (exp ζ)) '' vstrip ρ with hA
  have hAc : IsPreconnected A := convex_vstrip.isPreconnected.image _
    (X.phi_diff.continuousOn.comp continuous_exp.continuousOn fun ζ hζ => one_lt_exp_of hζ)
  have hAO : A ⊆ O \ K := by
    rintro _ ⟨ζ, hζ, rfl⟩; exact ⟨hfar _ (one_lt_exp_of hζ) (exp_lt_of hζ), X.phi_maps (one_lt_exp_of hζ)⟩
  have hnear : ∀ x ∈ K, ∀ᶠ u in 𝓝 x, u ∈ K ∪ A := fun x hx => by
    filter_upwards [X.near hx he] with u hu
    by_cases h : u ∈ K
    · exact Or.inl h
    · right
      have h1 : 1 < ‖Θ u‖ := X.theta_maps h
      have h2 : ‖Θ u‖ < Real.exp ρ := hu h
      have h0 : Θ u ≠ 0 := norm_pos_iff.1 (by linarith)
      refine ⟨log (Θ u), ?_, by simp only []; rw [exp_log h0, X.right u h]⟩
      change (log (Θ u)).re ∈ Ioo 0 ρ
      rw [log_re]; exact ⟨Real.log_pos h1, (Real.log_lt_iff_lt_exp (by linarith)).2 h2⟩
  have hopen : ∀ U : Set ℂ, IsOpen U → A ⊆ U → IsOpen (U ∪ K) := fun U hU hAU => isOpen_iff_mem_nhds.2 fun x hx => by
    rcases hx with hx | hx
    · exact mem_of_superset (hU.mem_nhds hx) subset_union_left
    · filter_upwards [hnear x hx] with u hu
      rcases hu with h | h
      · exact Or.inr h
      · exact Or.inl (hAU h)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hUV hd
  have hOK : IsOpen (O \ K) := hO.sdiff hK
  have key : ∀ U V : Set ℂ, IsOpen U → IsOpen V → O \ K ⊆ U ∪ V → O \ K ∩ (U ∩ V) = ∅ → A ⊆ U → O \ K ⊆ U ∨ O \ K ⊆ V := by
    intro U V hU hV hUV hd hAU
    have h1 := (isPreconnected_iff_subset_of_disjoint.1 hc) ((O \ K ∩ U) ∪ K) (O \ K ∩ V) (hopen _ (hOK.inter hU) (subset_inter hAO hAU)) (hOK.inter hV)
      (fun u hu => by
        by_cases h : u ∈ K
        · exact Or.inl (Or.inr h)
        · rcases hUV ⟨hu, h⟩ with h' | h'
          · exact Or.inl (Or.inl ⟨⟨hu, h⟩, h'⟩)
          · exact Or.inr ⟨⟨hu, h⟩, h'⟩)
      (by
        rw [eq_empty_iff_forall_notMem]
        rintro u ⟨-, h1 | h1, h2⟩
        · have : u ∈ O \ K ∩ (U ∩ V) := ⟨h1.1, h1.2, h2.2⟩
          rw [hd] at this; exact this
        · exact h2.1.2 h1)
    rcases h1 with h1 | h1
    · left; intro u hu
      rcases h1 hu.1 with h | h
      · exact h.2
      · exact absurd h hu.2
    · right; intro u hu; exact (h1 hu.1).2
  rcases (isPreconnected_iff_subset_of_disjoint.1 hAc) U V hU hV (hAO.trans hUV) (by
    rw [← subset_empty_iff, ← hd]; exact inter_subset_inter_left _ hAO) with h | h
  · exact key U V hU hV hUV hd h
  · exact (key V U hV hU (by rwa [union_comm]) (by rwa [inter_comm V U]) h).symm

lemma pre_out : IsPreconnected {v : ℂ | 1 ≤ ‖v‖} := by
  have : {v : ℂ | 1 ≤ ‖v‖} = exp '' {z : ℂ | 0 ≤ z.re} := by
    ext v; constructor
    · intro hv
      have hv' : 1 ≤ ‖v‖ := hv
      have h0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
      exact ⟨log v, by rw [mem_ofPred_eq, log_re]; exact Real.log_nonneg hv, exp_log h0⟩
    · rintro ⟨z, hz, rfl⟩; rw [mem_ofPred_eq, norm_exp]; exact Real.one_le_exp hz
  rw [this]; exact (convex_halfSpace_re_ge 0).isPreconnected.image _ continuous_exp.continuousOn

/-- `A` contains the points of the disk near the circle: then `A` and the outside of the disk form a connected set -/
lemma pre_union {A : Set ℂ} (hA : IsPreconnected A) {r : ℝ} (hr : r < 1) (h : ∀ v : ℂ, r < ‖v‖ → ‖v‖ < 1 → v ∈ A) : IsPreconnected (A ∪ {v | 1 ≤ ‖v‖}) := by
  have h2 : (1 : ℂ) ∈ closure A := by
    have k1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
      simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto k1 ?_
    filter_upwards [Ioo_mem_nhdsLT (show max r 0 < 1 by simp [hr])] with t ht
    have h0 : 0 < t := (le_max_right _ _).trans_lt ht.1
    exact h _ (by rw [norm_real, Real.norm_of_nonneg h0.le]; exact (le_max_left _ _).trans_lt ht.1) (by rw [norm_real, Real.norm_of_nonneg h0.le]; exact ht.2)
  have h3 : IsPreconnected (insert 1 A) := hA.subset_closure (subset_insert _ _) (insert_subset h2 subset_closure)
  have h4 := h3.union 1 (mem_insert _ _) (show (1 : ℂ) ∈ {v : ℂ | 1 ≤ ‖v‖} by simp) pre_out
  convert h4 using 1
  ext v; simp only [mem_union, mem_insert_iff, mem_ofPred_eq]
  constructor
  · rintro (h | h); exacts [.inl (.inr h), .inr h]
  · rintro ((rfl | h) | h); exacts [.inr (by simp), .inl h, .inr h]


/-- A bounded simply connected planar domain has connected complement:
every complementary component is unbounded, hence meets the same
connected exterior annular region beyond a sufficiently large circle. -/
theorem bounded_simplyConnected_full {U : Set ℂ} (hU : IsOpen U)
    (hUs : IsSimplyConnected U) (hUb : IsBounded U) : IsPreconnected Uᶜ := by
  obtain ⟨R,hR⟩ := hUb.exists_norm_le
  let B := |R|+1
  have hB : 0 < B := by positivity
  have hBc : (B:ℂ)≠0 := by exact_mod_cast hB.ne'
  let W : Set ℂ := {z | B≤‖z‖}
  have hWe : W = (fun z : ℂ=>B*z) '' {z : ℂ | 1≤‖z‖} := by
    ext z
    constructor
    · intro hz
      refine ⟨z/(B:ℂ),?_,mul_div_cancel₀ _ hBc⟩
      change 1≤‖z/(B:ℂ)‖
      rw [norm_div,norm_real,Real.norm_of_nonneg hB.le,le_div_iff₀ hB,one_mul]
      exact hz
    · rintro ⟨w,hw,rfl⟩
      change B≤‖(B:ℂ)*w‖
      rw [norm_mul,norm_real,Real.norm_of_nonneg hB.le]
      simpa using mul_le_mul_of_nonneg_left (show 1≤‖w‖ from hw) hB.le
  have hWc : IsPreconnected W := by rw [hWe]; exact pre_out.image _ (by fun_prop)
  have hWU : W⊆Uᶜ := fun z hz h => by
    have h1:=hR z h
    change B≤‖z‖ at hz
    dsimp [B] at hz
    linarith [le_abs_self R]
  have hWB : (B:ℂ)∈W := by change B≤‖(B:ℂ)‖; rw [norm_real,Real.norm_of_nonneg hB.le]
  have hsub (z : ℂ) (hz : z∈Uᶜ) : W⊆connectedComponentIn Uᶜ z := by
    have hn : ¬IsBounded (connectedComponentIn Uᶜ z) :=
      fun h=>hz (hUs.filledHull_subset hU (TauCeti.mem_filledHull_iff.mpr h))
    obtain ⟨w,hw,hwW⟩ : ∃ w∈connectedComponentIn Uᶜ z,w∈W := by
      by_contra! no
      exact hn (isBounded_closedBall.subset fun w hw=>mem_closedBall_zero_iff.mpr (le_of_lt (lt_of_not_ge (no w hw))))
    have ht := hWc.subset_connectedComponentIn hwW hWU
    exact (connectedComponentIn_eq hw) ▸ ht
  have he : connectedComponentIn Uᶜ (B:ℂ) = Uᶜ := by
    refine subset_antisymm (connectedComponentIn_subset _ _) fun z hz=>?_
    have h := hsub z hz hWB
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn hz
  rw [← he]
  exact isPreconnected_connectedComponentIn

end GeneralMultibrot.CanonicalFullContinuum
