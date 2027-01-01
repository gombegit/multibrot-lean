/- Degree-neutral local incoming/return coordinate data, adapted from Kaarel Kurik,
MLC/TwoCoords.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
The actual degree-d parabolic root model stays an explicit input. -/
module
public import GeneralMultibrot.SatelliteTwoCoordsRoot
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.Passage
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
variable [Deg:CuspDegree]
/-- Koebe's quarter and growth theorems on the disk of radius `ρ`. -/
lemma koebe_disk {f : ℂ → ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ f (ball a ρ))
    (hi : InjOn f (ball a ρ)) : ball (f a) (ρ * ‖deriv f a‖ / 4) ⊆ f '' ball a ρ ∧
      ∀ t : ℝ, t < 1 → ∀ w, ‖w - a‖ ≤ t * ρ → ‖f w - f a‖ ≤ ρ * ‖deriv f a‖ * t / (1 - t) ^ 2 := by
  refine ⟨GeneralMultibrot.KoebeQuarter.quarter' hρ hd hi, fun t ht w hw => ?_⟩
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set q : ℂ → ℂ := fun z => f (a + ρ * z) with hq
  have hm : MapsTo (fun z:ℂ=>a+ρ*z) (ball 0 1) (ball a ρ) := fun z hz=>by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ.le]
    have := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have h1 : DifferentiableOn ℂ q (ball 0 1) := hd.comp (by fun_prop) hm
  have h2 : InjOn q (ball 0 1) := by
    intro z hz w hw h
    have he := hi (hm hz) (hm hw) h
    exact mul_left_cancel₀ hρc (add_left_cancel he)
  have h3 : deriv q 0=ρ*deriv f a := by
    have hf := (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).hasDerivAt
    have hs : HasDerivAt (fun z:ℂ=>a+ρ*z) (ρ:ℂ) 0 := by
      convert (((hasDerivAt_id (0:ℂ)).const_mul (ρ:ℂ)).const_add a) using 1 <;> simp
    have h : HasDerivAt q (deriv f a * ρ) 0 := by
      have hf' : HasDerivAt f (deriv f a) (a+(ρ:ℂ)*0) := by simpa using hf
      simpa [q,Function.comp_def] using hf'.comp 0 hs
    rw [h.deriv,mul_comm]
  set z := (w - a) / ρ with hz
  have hzn : ‖z‖ ≤ t := by
    rw [hz, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]; exact hw
  have h6 := GeneralMultibrot.UnboundedKoebeGrowth.growth h1 h2 (hzn.trans_lt ht)
  have e1 : q z = f w := by simp only [hq, hz]; congr 1; field_simp; ring
  have e2 : q 0 = f a := by simp [hq]
  rw [e1, e2, h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at h6
  refine h6.trans ?_
  have h7 : 0 < 1 - t := by linarith
  have h8 : 1 - t ≤ 1 - ‖z‖ := by linarith
  have h9 : 0 ≤ t := (norm_nonneg z).trans hzn
  gcongr

/-- A sequence with steps `C/j²` converges with the error `2C/j`. -/
lemma tail_sum {a : ℕ → ℂ} {C : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hC : 0 ≤ C) (h : ∀ j, J ≤ j → ‖a (j + 1) - a j‖ ≤ C / j ^ 2) :
    (∀ j, J ≤ j → ∀ m, ‖a (j + m) - a j‖ ≤ 2 * C / j) ∧
    ∃ L, Tendsto a atTop (𝓝 L) ∧ ∀ j, J ≤ j → ‖L - a j‖ ≤ 2 * C / j := by
  have key : ∀ j, J ≤ j → ∀ m : ℕ, ‖a (j + m) - a j‖ ≤ 2 * C / j - 2 * C / (j + m) := by
    intro j hj m
    have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hJ.trans hj
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := h (j + m) (by omega)
      have hx : (1 : ℝ) ≤ j + m := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                                      linarith
      have e : a (j + (m + 1)) - a j = (a (j + m + 1) - a (j + m)) + (a (j + m) - a j) := by
        rw [← add_assoc]; ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add h1 ih).trans ?_)
      push_cast
      rw [← add_assoc]
      set x : ℝ := j + m
      have h2 : C / x ^ 2 ≤ 2 * C / x - 2 * C / (x + 1) := by
        have e2 : 2 * C / x - 2 * C / (x + 1) = C * (2 / (x * (x + 1))) := by field_simp; ring
        rw [e2, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  have key' : ∀ j, J ≤ j → ∀ m : ℕ, ‖a (j + m) - a j‖ ≤ 2 * C / j := fun j hj m =>
    (key j hj m).trans (sub_le_self _ (by positivity))
  refine ⟨key', ?_⟩
  have hcs : CauchySeq a := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
    refine ⟨max J N, fun m hm => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h0 : (0 : ℝ) < (max J N : ℕ) := by exact_mod_cast (le_max_left J N).trans' hJ
    rw [dist_eq_norm]
    refine (key' _ (le_max_left _ _) d).trans_lt ?_
    have h1 : (N : ℝ) ≤ (max J N : ℕ) := by exact_mod_cast le_max_right _ _
    rw [div_lt_iff₀ h0]; rw [div_lt_iff₀ hε] at hN; nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L, hL, fun j hj => ?_⟩
  have h2 : Tendsto (fun m => a (j + m) - a j) atTop (𝓝 (L - a j)) := by
    have := (tendsto_add_atTop_iff_nat j).2 hL
    exact (this.congr fun m => by rw [add_comm]).sub_const _
  exact le_of_tendsto h2.norm (Eventually.of_forall (key' j hj))

/-- The facts on one component that the rest of the section uses: the chart in phase 0 (`c`), the constants of `Base`,
and the results of Lemma 18.1. `OC` is a second basin (`D_{n-h}`). -/
structure Loc (R : Root) (c : Comp) (C : ℝ) (j₀ : ℕ) : Prop where
  base : Base c C j₀
  one : 1 ≤ j₀
  F_eq : c.F 0 = R.F
  u_eq : ∀ j, c.u j 0 = R.F^[j] 0
  open_D : IsOpen (R.D 0)
  surj : R.F '' R.D 0 = R.D 0
  zero_mem : (0 : ℂ) ∈ R.D 0
  disk : ∀ j, j₀ ≤ j → ∀ x : ℂ, ‖x‖ < 1 / 100 → c.ch j 0 x ∈ R.D 0
  other : ∃ D' : Set ℂ, Disjoint (R.D 0) D' ∧ MapsTo R.F D' D' ∧
    ∀ j, j₀ ≤ j → ∀ x : ℂ, ‖x + 1‖ < 1 / 200 → c.ch j 0 x ∈ D'
  conj : ∃ Φ, Conf Φ (R.D 0) ∧ Φ I = 0 ∧ ∀ ζ ∈ Hp, R.F (Φ ζ) = Φ (rootHalfPlaneModel Deg.d ζ)
  vertex : ∃ α : ℂ, TendstoLocallyUniformlyOn (fun j => R.F^[j]) (fun _ => α) atTop (R.D 0) ∧ R.F α = α ∧
    Tendsto (fun j => c.u j 0) atTop (𝓝 α) ∧ Tendsto (fun j => c.e j 0) atTop (𝓝 0)

theorem RootHyp.loc {ι : Type*} {R : ι → Root} {S : ι → ℕ → Comp} {r : ℝ} (H : RootHyp R S r) :
    ∃ C : ℝ, ∃ j₀ k₀ : ℕ, ∀ i, k₀ ≤ (R i).k → Loc (R i) (S i 0) C j₀ := by
  obtain ⟨C, j₁, k₁, hC, h2, h1⟩ := H.base
  obtain ⟨k₂, j₂, h3⟩ := H.lemma_18_1bc
  refine ⟨C, max 1 (max j₁ j₂), max k₁ k₂, fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  have hB := h1 i hi.1 0 (H.n_pos i)
  have h3 := h3 i hi.2
  have hh := H.h_pos i
  have hhn := H.h_lt i
  obtain ⟨hz, hdis, hFD, α, hα⟩ := lemma_18_1a (H.basins i) (H.n_pos i)
  have hz0 : (0 : ℂ) = (R i).z 0 := rfl
  have h0D : (0 : ℂ) ∈ (R i).D 0 := mem_connectedComponentIn (hz 0)
  have hm : (R i).n - (R i).h < (R i).n := by omega
  have hle : ∀ j, max 1 (max j₁ j₂) ≤ j → j₁ ≤ j ∧ j₂ ≤ j := fun j hj => by
    simp only [max_le_iff] at hj; exact ⟨hj.2.1, hj.2.2⟩
  have hu : ∀ j, (S i 0).u j 0 = (R i).F^[j] 0 := fun j => by rw [Comp.u, H.F_root, H.z0_root]; rfl
  refine ⟨⟨hC, h2.trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)), fun j hj => hB.est j (hle j hj).1,
    fun j hj => hB.inn j (hle j hj).1, fun j hj => hB.out j (hle j hj).1, fun j hj => hB.shift j (hle j hj).1,
    fun j hj => hB.contr j (hle j hj).1⟩, le_max_left _ _, H.F_root i 0, hu, isOpen_interior.connectedComponentIn,
    hFD 0 (H.n_pos i), h0D, fun j hj x hx => ((h3 j (hle j hj).2).1 0 (H.n_pos i) x).1 hx,
    ⟨(R i).D ((R i).n - (R i).h), hdis 0 (H.n_pos i) _ hm (by omega),
      fun x hx => (hFD _ hm) ▸ mem_image_of_mem _ hx, fun j hj => (h3 j (hle j hj).2).2⟩, H.lemma_10_2b i,
    ⟨α 0, (hα 0 (H.n_pos i)).1, (hα 0 (H.n_pos i)).2.1, ?_, ?_⟩⟩
  · exact ((hα 0 (H.n_pos i)).1.tendsto_at h0D).congr fun j => (hu j).symm
  · have t1 := (hα 0 (H.n_pos i)).1.tendsto_at h0D
    have t2 := ((it_cont (R i).c (R i).h).tendsto _).comp t1
    rw [(hα 0 (H.n_pos i)).2.2] at t2
    have t3 := t2.sub t1
    rw [sub_self] at t3
    refine t3.congr fun j => ?_
    rw [Comp.e, H.u_eq, H.uh_eq, zero_add, Nat.mod_eq_of_lt hhn]
    have : (R i).F^[j] 0 = (R i).z (j * (R i).n + 0) := by rw [← Root.F_z]; rfl
    simp only [Function.comp, this]
    congr 1
    rw [Root.z, ← Function.iterate_add_apply, Root.z]; congr 1; ring


end GeneralMultibrot.SatelliteTwoCoords
