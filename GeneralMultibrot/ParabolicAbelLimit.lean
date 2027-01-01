/- Summable secant distortion constructs a genuine univalent Abel
coordinate as the limit of normalized iterates. This is the analytic
limit lemma for the actual reciprocal parabolic return. -/
module

public import GeneralMultibrot.ParabolicCriticalBasin
public import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
@[expose] public section

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.ParabolicAbelLimit
set_option maxHeartbeats 750000

/-- Right half-plane used by the reciprocal parabolic coordinate. -/
def halfPlane (R : ℝ) : Set ℂ := {z | R<z.re}

theorem halfPlane_open (R : ℝ) : IsOpen (halfPlane R) :=
  isOpen_lt continuous_const continuous_re

theorem halfPlane_convex (R : ℝ) : Convex ℝ (halfPlane R) :=
  (convex_Ioi R).linear_preimage Complex.reLm

/-- Exact iterated real-coordinate lower bound from positive drift. -/
theorem iterate_real_growth {R : ℝ} {T : ℂ→ℂ}
    (hRe : ∀ z∈halfPlane R,z.re+1/2≤(T z).re)
    {z : ℂ} (hz : z∈halfPlane R) (n : ℕ) :
    (T^[n] z).re≥z.re+(n:ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : T^[n] z∈halfPlane R := by
      change R<(T^[n] z).re
      have hz' : R<z.re := hz
      linarith [show (0:ℝ)≤n by positivity]
    rw [Function.iterate_succ_apply']
    push_cast
    linarith [hRe _ hn]

/-- Summable small secant errors on the successive high half-planes
bound the displacement of normalized iterate differences uniformly,
and bound the total deviation from their initial difference. -/
theorem normalized_iterate_distortion {R : ℝ} {T : ℂ→ℂ}
    (hRe : ∀ z∈halfPlane R,z.re+1/2≤(T z).re)
    {a : ℕ→ℝ} (ha : Summable a) (ha0 : ∀ j,0≤a j)
    (hsmall : ∑' j,a j < 1/2)
    (hsec : ∀ (n : ℕ) (z w : ℂ),z∈halfPlane (R+(n:ℝ)/2) →
      w∈halfPlane (R+(n:ℝ)/2) →
      ‖(T z-z)-(T w-w)‖≤a n*‖z-w‖)
    {z w : ℂ} (hz : z∈halfPlane R) (hw : w∈halfPlane R) :
    let D := fun n=>T^[n] z-T^[n] w
    (∀ n,‖D n‖≤2*‖z-w‖) ∧
    (∀ n,‖D (n+1)-D n‖≤2*‖z-w‖*a n) ∧
    (∀ n,‖D n-(z-w)‖≤2*‖z-w‖*∑' j,a j) := by
  intro D
  have hstep (n : ℕ) : ‖D (n+1)-D n‖≤a n*‖D n‖ := by
    have hz' : T^[n] z∈halfPlane (R+(n:ℝ)/2) := by
      change R+(n:ℝ)/2 < (T^[n] z).re
      have h : R<z.re := hz
      linarith [iterate_real_growth hRe hz n]
    have hw' : T^[n] w∈halfPlane (R+(n:ℝ)/2) := by
      change R+(n:ℝ)/2 < (T^[n] w).re
      have h : R<w.re := hw
      linarith [iterate_real_growth hRe hw n]
    have h := hsec n (T^[n] z) (T^[n] w) hz' hw'
    have he : D (n+1)-D n=(T (T^[n] z)-T^[n] z)-(T (T^[n] w)-T^[n] w) := by
      dsimp [D]
      have he (x : ℂ) : T^[n] (T x)=T (T^[n] x) :=
        (Function.iterate_succ_apply T n x).symm.trans (Function.iterate_succ_apply' T n x)
      rw [he,he]; ring
    rw [he]
    exact h
  have htel (n : ℕ) : ‖D n-(z-w)‖≤∑ j∈Finset.range n,‖D (j+1)-D j‖ := by
    have h := norm_sum_le (Finset.range n) (fun j=>D (j+1)-D j)
    rw [Finset.sum_range_sub] at h
    exact h
  have hsum (n : ℕ) : ∑ j∈Finset.range n,a j≤∑' j,a j :=
    ha.sum_le_tsum _ (fun j _=>ha0 j)
  have hB (n : ℕ) : ‖D n‖≤2*‖z-w‖ := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hn := htel n
      have hs : ∑ j∈Finset.range n,‖D (j+1)-D j‖ ≤
          ∑ j∈Finset.range n,(2*‖z-w‖*a j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := (hstep j).trans (mul_le_mul_of_nonneg_left (ih j (Finset.mem_range.mp hj)) (ha0 j))
        simpa [mul_comm] using hh
      rw [← Finset.mul_sum] at hs
      have hsum' := mul_le_mul_of_nonneg_left (hsum n) (show 0≤2*‖z-w‖ by positivity)
      have hδ : 2*‖z-w‖*∑' j,a j≤‖z-w‖ := by nlinarith [norm_nonneg (z-w),hsmall]
      have hnorm : ‖D n‖≤‖D n-(z-w)‖+‖z-w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (D n-(z-w)) (z-w)
      linarith
  have hinc (n : ℕ) : ‖D (n+1)-D n‖≤2*‖z-w‖*a n := by
    exact (hstep n).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hB n) (ha0 n))
  refine ⟨hB,hinc,fun n=>?_⟩
  have hs := (htel n).trans (Finset.sum_le_sum fun j _=>hinc j)
  rw [← Finset.mul_sum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (hsum n) (by positivity))

/-- A normalized iterate difference converges, because its exact
telescoping increments are absolutely summable. -/
theorem normalized_difference_converges {D : ℕ→ℂ} {a : ℕ→ℝ}
    (ha : Summable a) (hB : ∀ n,‖D (n+1)-D n‖≤a n) :
    ∃ v,Tendsto D atTop (𝓝 v) := by
  let h := fun n=>D (n+1)-D n
  have ha' : Summable (fun n=>‖h n‖) := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hB ha
  have hs : Summable h := ha'.of_norm
  have ht := hs.hasSum.tendsto_sum_nat
  have he : ∀ N : ℕ,∑ n∈Finset.range N,h n=D N-D 0 := by intro N; exact Finset.sum_range_sub D N
  refine ⟨(∑' n,h n)+D 0,?_⟩
  refine (ht.add_const (D 0)).congr fun N=>?_
  rw [he,sub_add_cancel]

/-- Genuine Abel coordinate, obtained without assuming an Abel
function exists. Its difference from identity is a strict contraction
on the half-plane. -/
theorem exists_abel_coordinate_of_summable_secants {R : ℝ} {T : ℂ→ℂ}
    (hT : DifferentiableOn ℂ T (halfPlane R))
    (hRe : ∀ z∈halfPlane R,z.re+1/2≤(T z).re)
    {a : ℕ→ℝ} (ha : Summable a) (ha0 : ∀ j,0≤a j)
    (hsmall : ∑' j,a j<1/2)
    (hsec : ∀ (n : ℕ) (z w : ℂ),z∈halfPlane (R+(n:ℝ)/2) →
      w∈halfPlane (R+(n:ℝ)/2) →
      ‖(T z-z)-(T w-w)‖≤a n*‖z-w‖)
    (hstep : ∀ z∈halfPlane R,Tendsto (fun n : ℕ=>T (T^[n] z)-T^[n] z) atTop (𝓝 1))
    {z₀ : ℂ} (hz₀ : z₀∈halfPlane R) :
    ∃ Φ : ℂ→ℂ,DifferentiableOn ℂ Φ (halfPlane R) ∧ InjOn Φ (halfPlane R) ∧
      Φ z₀=0 ∧ (∀ z∈halfPlane R,Φ (T z)=Φ z+1) ∧
      (∀ z∈halfPlane R,Tendsto (fun n : ℕ=>T^[n] z-T^[n] z₀) atTop (𝓝 (Φ z))) ∧
      (∀ z∈halfPlane R,∀ w∈halfPlane R,
        ‖(Φ z-Φ w)-(z-w)‖≤2*(∑' j,a j)*‖z-w‖) := by
  let U := halfPlane R
  let D := fun (n:ℕ) (z:ℂ)=>T^[n] z-T^[n] z₀
  have hMap : MapsTo T U U := by
    intro z hz
    change R<(T z).re
    have hr : R<z.re := hz
    linarith [hRe z hz]
  have hHol (n : ℕ) : DifferentiableOn ℂ (D n) U := by
    have hi : DifferentiableOn ℂ (T^[n]) U := by
      induction n with
      | zero => exact differentiableOn_id
      | succ n ih =>
        rw [Function.iterate_succ']
        exact hT.comp ih (hMap.iterate n)
    exact hi.sub_const _
  have hB (z : ℂ) (hz : z∈U) := normalized_iterate_distortion hRe ha ha0 hsmall hsec hz hz₀
  have hlimExists : ∀ z∈U,∃ v,Tendsto (fun n=>D n z) atTop (𝓝 v) := by
    intro z hz
    exact normalized_difference_converges (ha.mul_left (2*‖z-z₀‖)) (hB z hz).2.1
  choose! Φ hΦ using hlimExists
  have hΦ0 : Φ z₀=0 := tendsto_nhds_unique (hΦ z₀ hz₀)
    (tendsto_const_nhds.congr fun n=>by simp [D])
  have hDist (z : ℂ) (hz : z∈U) (w : ℂ) (hw : w∈U) :
      ‖(Φ z-Φ w)-(z-w)‖≤2*(∑' j,a j)*‖z-w‖ := by
    have ht := (((hΦ z hz).sub (hΦ w hw)).sub_const (z-w)).norm
    refine le_of_tendsto ht (Eventually.of_forall fun n=>?_ )
    have he : D n z-D n w=T^[n] z-T^[n] w := by dsimp [D]; ring
    rw [he]
    simpa [mul_comm,mul_left_comm,mul_assoc] using
      (normalized_iterate_distortion hRe ha ha0 hsmall hsec hz hw).2.2 n
  have hInj : InjOn Φ U := by
    intro z hz w hw he
    have h := hDist z hz w hw
    rw [he,sub_self,zero_sub,norm_neg] at h
    by_contra hne
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith
  have hConj (z : ℂ) (hz : z∈U) : Φ (T z)=Φ z+1 := by
    have h₁ := hΦ (T z) (hMap hz)
    have h₂ := (hΦ z hz).add (hstep z hz)
    refine tendsto_nhds_unique h₁ (h₂.congr fun n=>?_)
    dsimp [D]
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']
    ring
  let 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ)≤atTop := Ultrafilter.of_le _
  obtain ⟨G,hG,hGl⟩ := RayNormalFamily.montel (𝒰:=𝒰) (F:=D) (halfPlane_open R)
    (fun x hx=>by
      obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp (halfPlane_open R) x hx
      refine ⟨r,hr,2*(r+‖x-z₀‖),Eventually.of_forall fun j=>⟨(hHol j).mono hr',?_⟩⟩
      intro w hw
      refine ((hB w (hr' hw)).1 j).trans ?_
      have htri := norm_sub_le w x
      have ht : ‖w-z₀‖≤‖w-x‖+‖x-z₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (w-x) (x-z₀)
      linarith [mem_ball_iff_norm.mp hw])
  have heq : EqOn Φ G U := fun w hw=>tendsto_nhds_unique ((hΦ w hw).mono_left h𝒰) (hGl.tendsto_at hw)
  refine ⟨Φ,hG.congr heq,hInj,hΦ0,hConj,hΦ,hDist⟩

end GeneralMultibrot.ParabolicAbelLimit
