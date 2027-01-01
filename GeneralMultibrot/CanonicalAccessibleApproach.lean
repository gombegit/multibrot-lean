/-
Private general-degree Multibrot. Genuine radial landing is inherited
by a proper ordinary approach whose lateral displacement is little-o
of height. The comparison follows from the actual bounded holomorphic
cover, Schwarz derivative estimate and horizontal mean value. No
general boundary extension is asserted.
-/
module
public import GeneralMultibrot.CanonicalAccessibleOrdinaryMarks
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section
open Set Filter Topology Function Complex Metric Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S isOpen_S)

/-- True horizontal comparison near the lower ideal line. -/
theorem bounded_AF_horizontal_comparison {Y : Set ℂ} {N : Filter ℂ}
    {P : ℂ→ℂ} {h M : ℝ} (A : AF Y N P h)
    (hM : ∀ z∈Y,‖z‖≤M) {x : ℝ} {z : ℂ}
    (hz0 : 0<z.im) (hzh : 2*z.im<h) :
    ‖P z-P ((x:ℂ)+z.im*I)‖≤(2*M/z.im)*|z.re-x| := by
  let y := z.im
  let w := (x:ℂ)+y*I
  let H := {v : ℂ|v.im=y}
  have hy : 0<y := hz0
  have hyh : y<h := by dsimp [y];linarith
  have hS : H⊆S h := fun v hv=>by change v.im=y at hv;rw [S];exact ⟨hv.symm ▸ hy,hv.symm ▸ hyh⟩
  have hDer : ∀ v∈H,‖deriv P v‖≤2*M/y := by
    intro v hv
    have hB : ball v y⊆S h := by
      intro u hu
      have hu' : ‖u-v‖<y := by simpa [Metric.mem_ball,Complex.dist_eq] using hu
      have hIm := abs_lt.mp ((abs_im_le_norm (u-v)).trans_lt hu')
      change v.im=y at hv
      rw [sub_im,hv] at hIm
      exact ⟨by linarith [hIm.1],by linarith [hIm.2,hzh]⟩
    have hV : MapsTo P (ball v y) (closedBall (P v) (2*M)) := by
      intro u hu
      rw [mem_closedBall,Complex.dist_eq]
      exact (norm_sub_le _ _).trans (by linarith [hM _ (A.maps (hB hu)),hM _ (A.maps (hS hv))])
    exact Complex.norm_deriv_le_div_of_mapsTo_ball (A.diff.mono hB) hV hy
  have hC : Convex ℝ H := (convex_singleton y).linear_preimage Complex.imLm
  have hw : w∈H := by simp [w,H]
  have hz : z∈H := rfl
  have hh := hC.norm_image_sub_le_of_norm_deriv_le
    (fun v hv=>A.diff.differentiableAt ((isOpen_S h).mem_nhds (hS hv))) hDer hw hz
  have he : z-w=((z.re-x:ℝ):ℂ) := by apply Complex.ext <;> simp [w,y]
  rw [he,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

/-- The limit of a genuine radial curve remains its limit along any
almost-vertical marked approach in the ordinary strip coordinate. -/
theorem actual_radial_almost_vertical_limit {Y : Set ℂ} {N : Filter ℂ}
    {P : ℂ→ℂ} {h x : ℝ} (A : AF Y N P h) (hY : IsBounded Y)
    {l : ℂ} (hRad : Tendsto (fun t : ℝ=>P ((x:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l))
    {T : Type*} {L : Filter T} {z : T→ℂ}
    (hIm : Tendsto (fun t=>(z t).im) L (𝓝[>] 0))
    (hRatio : Tendsto (fun t=>((z t).re-x)/(z t).im) L (𝓝 0)) :
    Tendsto (fun t=>P (z t)) L (𝓝 l) := by
  obtain ⟨M,hM⟩ := hY.exists_norm_le
  let g : T→ℂ := fun t=>P ((x:ℂ)+(z t).im*I)
  have hg : Tendsto g L (𝓝 l) := hRad.comp hIm
  have hE : ∀ᶠ t in L,0<(z t).im∧2*(z t).im<h := by
    have hI : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ),y∈Ioo 0 (h/2) := Ioo_mem_nhdsGT (half_pos A.h_pos)
    exact (hIm.eventually hI).mono (fun t ht=>⟨ht.1,by linarith [ht.2]⟩)
  have hBound : ∀ᶠ t in L,‖P (z t)-g t‖≤2*M*|((z t).re-x)/(z t).im| := by
    filter_upwards [hE] with t ht
    have he := bounded_AF_horizontal_comparison A hM ht.1 ht.2 (x:=x)
    dsimp [g]
    rw [abs_div,abs_of_pos ht.1]
    convert he using 1 <;> ring
  have hZero : Tendsto (fun t=>‖P (z t)-g t‖) L (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hBound
      (by simpa using hRatio.abs.const_mul (2*M))
  have he : Tendsto (fun t=>P (z t)-g t) L (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hZero
  have hh := he.add hg
  simpa using hh

end GeneralMultibrot.CanonicalIdeal
