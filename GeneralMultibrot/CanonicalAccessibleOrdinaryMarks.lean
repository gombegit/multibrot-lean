/-
Private general-degree Multibrot. Genuine accessible ordinary marker
in every open marked side of a bounded physical AF collar. The
one-turn low sheet is an actual holomorphic injection; finite physical
area gives integrable derivative on a rectangle, Fubini gives an
integrable vertical derivative at almost every mark, and the actual
physical radial curve has a finite limit. This is not boundary LC.
-/
module
public import GeneralMultibrot.CanonicalFiniteCutPaths
public import GeneralMultibrot.CanonicalActualRadialSides
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Area

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory Metric Bornology
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S isOpen_S)

def lowSideBox (a b k : ℝ) : Set ℂ := {z|z.re∈Ioo a b∧z.im∈Ioo 0 k}

lemma lowSideBox_open (a b k : ℝ) : IsOpen (lowSideBox a b k) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

lemma lowSideBox_bounded (a b k : ℝ) : IsBounded (lowSideBox a b k) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨|a|+|b|+|k|,?_⟩
  intro z hz
  have h1 : |z.re|≤|a|+|b| := abs_le.mpr ⟨by linarith [hz.1.1,neg_abs_le a,abs_nonneg b],
    by linarith [hz.1.2,le_abs_self b,abs_nonneg a]⟩
  have h2 : |z.im|≤|k| := abs_le.mpr ⟨by linarith [hz.2.1,abs_nonneg k],by linarith [hz.2.2,le_abs_self k]⟩
  exact (norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- Almost every ordinary coordinate in any subinterval of width at
most one has a finite-energy true radial curve. The result supplies
a choice off any finite collection of side marks. -/
theorem actual_low_radial_integrable {Y : Set ℂ} {N : Filter ℂ}
    {P : ℂ→ℂ} {h a b : ℝ} (A : AF Y N P h) (hY : IsBounded Y)
    (hab : a<b) (hb : b≤a+1) :
    ∃ k>0,k<h∧(∀ᵐ x : ℝ ∂(volume.restrict (Ioo a b)),
      IntegrableOn (fun y : ℝ=>deriv P ((x:ℂ)+y*I)) (Ioo 0 k) volume) := by
  obtain ⟨δ,hδ,hFib⟩ := A.inj
  let k := min h δ/2
  have hk : 0<k := half_pos (lt_min A.h_pos hδ)
  have hkh : k<h := (half_lt_self (lt_min A.h_pos hδ)).trans_le (min_le_left _ _)
  have hkδ : k<δ := (half_lt_self (lt_min A.h_pos hδ)).trans_le (min_le_right _ _)
  let R := lowSideBox a b k
  have hRo : IsOpen R := lowSideBox_open _ _ _
  have hRs : R⊆S h := fun z hz=>⟨hz.2.1,hz.2.2.trans hkh⟩
  have hi : InjOn P R := by
    intro z hz w hw he
    obtain ⟨n,hn⟩ := hFib z (hRs hz) w (hRs hw) (hz.2.2.trans hkδ) (hw.2.2.trans hkδ) he
    have hN := congrArg Complex.re hn
    simp at hN
    have hn' : (-1:ℝ)<n∧(n:ℝ)<1 :=
      ⟨by linarith [hz.1.2,hw.1.1],by linarith [hz.1.1,hw.1.2]⟩
    have hNZ : (-1:ℤ)<n∧n<1 := by exact_mod_cast hn'
    have hn0 : n=0 := by omega
    simpa [hn0] using hn.symm
  have hIm : IsBounded (P '' R) := hY.subset (image_subset_iff.mpr (A.maps.mono_left hRs))
  have hE : IntegrableOn (fun z=>‖deriv P z‖^2) R volume :=
    TauCeti.integrableOn_norm_deriv_sq
      (fun z hz=>A.diff.differentiableAt ((isOpen_S h).mem_nhds (hRs hz))) hRo.measurableSet.nullMeasurableSet hi
      hIm.measure_lt_top.ne
  have hC : IntegrableOn (fun z : ℂ=>(1:ℝ)) R volume :=
    integrableOn_const (lowSideBox_bounded a b k).measure_lt_top.ne
  have hL : IntegrableOn (deriv P) R volume :=
    (hC.add hE).mono' (measurable_deriv P).aestronglyMeasurable
      (Eventually.of_forall (fun z=>by dsimp; nlinarith [sq_nonneg (‖deriv P z‖-1/2)]))
  let E := Complex.measurableEquivRealProd.symm
  have hprod := (Complex.volume_preserving_equiv_real_prod.symm.integrableOn_comp_preimage
    E.measurableEmbedding).mpr hL
  have hRprod : E ⁻¹' R=Ioo a b ×ˢ Ioo 0 k := by
    ext q
    change E q∈R↔q∈Ioo a b ×ˢ Ioo 0 k
    simp [E,R,lowSideBox,Complex.measurableEquivRealProd_symm_apply]
  rw [hRprod] at hprod
  have hLprod : Integrable (fun q : ℝ×ℝ=>deriv P ((q.1:ℂ)+q.2*I))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo 0 k))) := by
    rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    simpa only [IntegrableOn,Function.comp_def,Complex.measurableEquivRealProd_symm_apply,Complex.mk_eq_add_mul_I] using hprod
  exact ⟨k,hk,hkh,hLprod.prod_right_ae⟩

/-- A true integrable vertical derivative implies actual radial
physical landing at finite height zero. -/
theorem actual_radial_limit_of_integrable {Y : Set ℂ} {N : Filter ℂ}
    {P : ℂ→ℂ} {h x k : ℝ} (A : AF Y N P h) (hk : 0<k) (hkh : k<h)
    (hL : IntegrableOn (fun y : ℝ=>deriv P ((x:ℂ)+y*I)) (Ioo 0 k) volume) :
    ∃ l : ℂ,Tendsto (fun y : ℝ=>P ((x:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l) := by
  let D : ℝ→ℂ := fun y=>deriv P ((x:ℂ)+y*I)*I
  let G : ℝ→ℂ := fun y=>P ((x:ℂ)+y*I)
  let y₀ := k/2
  have hY₀ : y₀∈Ioo 0 k := ⟨half_pos hk,half_lt_self hk⟩
  have hD : IntervalIntegrable D volume 0 k :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hk.le).mpr (hL.mul_const I)
  have hDer (s : ℝ) (hs : s∈Ioo 0 k) : HasDerivAt G (D s) s := by
    have hS : ((x:ℂ)+s*I)∈S h := by simp [S,hs.1,hs.2.trans hkh]
    have h1 := (A.diff.differentiableAt ((isOpen_S h).mem_nhds hS)).hasDerivAt
    have h2 := ((hasDerivAt_id (s:ℂ)).mul_const I).const_add (x:ℂ)
    simpa [G,D] using (h1.comp (s:ℂ) h2).comp_ofReal
  have hEq : ∀ s∈Ioo 0 k,G s=G y₀+∫ y in y₀..s,D y := by
    intro s hs
    have hsub : uIcc y₀ s⊆Ioo 0 k := by
      rw [←segment_eq_uIcc]
      exact (convex_Ioo (0:ℝ) k).segment_subset hY₀ hs
    have hsub' : uIcc y₀ s⊆uIcc 0 k := by
      rw [uIcc_of_le hk.le]
      exact hsub.trans Ioo_subset_Icc_self
    have hE := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht=>hDer t (hsub ht)) (hD.mono_set hsub')
    rw [hE]
    abel
  let l := G y₀+∫ y in y₀..0,D y
  have hCont : ContinuousOn (fun s=>G y₀+∫ y in y₀..s,D y) (Icc 0 k) := by
    apply continuousOn_const.add
    have he := intervalIntegral.continuousOn_primitive_interval' hD
      (show y₀∈uIcc (0:ℝ) k from by rw [uIcc_of_le hk.le];exact Ioo_subset_Icc_self hY₀)
    rwa [uIcc_of_le hk.le] at he
  have h0 := (hCont 0 ⟨le_rfl,hk.le⟩).tendsto
  have hsub : 𝓝[>] (0:ℝ)≤𝓝[Icc 0 k] 0 := by
    apply nhdsWithin_le_iff.mpr
    have he : ∀ᶠ y in 𝓝[>] (0:ℝ),y∈Ioo 0 k := Ioo_mem_nhdsGT hk
    exact he.mono Ioo_subset_Icc_self
  refine ⟨l,(h0.mono_left hsub).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hk] with y hy
  exact (hEq y hy).symm

/-- Every open interval of ordinary side coordinates contains a
genuine accessible marker, even after excluding an arbitrary finite
set of real labels. -/
theorem actual_accessible_ordinary_mark {Y : Set ℂ} {N : Filter ℂ}
    {P : ℂ→ℂ} {h a b : ℝ} (A : AF Y N P h) (hY : IsBounded Y)
    (hab : a<b) (hb : b≤a+1) {Bad : Set ℝ} (hBad : Bad.Finite) :
    ∃ x∈Ioo a b,x∉Bad∧∃ l : ℂ,Tendsto (fun y : ℝ=>P ((x:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨k,hk,hkh,hAE⟩ := actual_low_radial_integrable A hY hab hb
  letI : NeBot (ae (volume.restrict (Ioo a b))) := ae_restrict_neBot.mpr (by
    rw [Real.volume_Ioo];exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
  have hAb : ∀ᵐ x ∂volume.restrict (Ioo a b),x∈Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hNoBad : ∀ᵐ x ∂volume.restrict (Ioo a b),x∉Bad := by
    have hZero : volume Bad=0 := hBad.measure_zero volume
    exact ae_mono Measure.restrict_le_self (ae_iff.mpr (by simpa using hZero))
  obtain ⟨x,hx,hbad,hL⟩ := (hAb.and (hNoBad.and hAE)).exists
  exact ⟨x,hx,hbad,actual_radial_limit_of_integrable A hk hkh hL⟩

end GeneralMultibrot.CanonicalIdeal
