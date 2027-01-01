/-
Private general-degree Multibrot. Combine actual physical small
connected excursion control with the genuine marked AF low collar
and exact no-extra-turn theorem. A sufficiently short excursion
starting and ending on the SAME actual circular side is genuinely
side-trivial in its real universal-cover marking, not just modulo
an ordinary winding number.
-/
module
public import GeneralMultibrot.CanonicalShortConnectedExcursion
public import GeneralMultibrot.CanonicalShortSameSideDeck

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
set_option maxHeartbeats 1800000

/-- Actual small lower collar capture: if the physical path stays in
the image of a smaller low strip and starts at the chosen lower ideal
line, its continuous lift never escapes the larger low strip.
Exactly the low AF deck-fiber property excludes first crossing. -/
theorem actual_lower_collar_capture {Y : Set ℂ} {P : ℂ→ℂ} {h : ℝ}
    {N : Filter ℂ} (A : AF Y N P h) {ε τ : ℝ} (hτ : 0<τ) (hτε : τ<ε) (hτh : τ<h)
    (hFib : ∀ z∈S h,∀ w∈S h,z.im<ε→w.im<ε→P z=P w→∃ n : ℤ,w=z+n)
    {e : ℝ} {J K : Set ℝ} (β : ProperIdealPath h 0 e J K)
    (hPhys : ∀ t∈Ioo (0:I) 1,P (β.path t)∈P '' S (τ/2)) :
    ∀ t∈Ioo (0:I) 1,β.path t∈S τ := by
  intro t ht
  refine ⟨(β.interior t ht).1,?_⟩
  by_contra! hn
  let g : I→ℝ := fun s=>(β.path s).im
  have hg : Continuous g := continuous_im.comp β.path.continuous
  have h0 : g 0=0 := β.start.2
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (show (0:I)≤t from t.2.1) hg.continuousOn
    (show τ∈Icc (g 0) (g t) from ⟨h0.symm ▸ hτ.le,hn⟩)
  have hu₀ : 0<u := lt_of_le_of_ne hu.1 (fun he0=>by rw [←he0,h0] at he;exact hτ.ne' he.symm)
  have hut : u∈Ioo (0:I) 1 := ⟨hu₀,hu.2.trans_lt ht.2⟩
  obtain ⟨w,hw,hwP⟩ := hPhys u hut
  have hwu : w∈S h := ⟨hw.1,hw.2.trans (half_lt_self hτ |>.trans hτh)⟩
  have heIm : (β.path u).im=τ := he
  obtain ⟨n,hn⟩ := hFib _ (β.interior u hut) w hwu (heIm.symm ▸ hτε)
    (hw.2.trans (half_lt_self hτ |>.trans hτε)) hwP.symm
  have hEq := congrArg Complex.im hn
  have hIm : w.im=τ := by simpa [heIm] using hEq
  linarith [hw.2]

/-- Direction normalization has a uniform 2-Lipschitz bound outside
the closed unit disk. -/
lemma intrinsicDirection_dist_le {z w : ℂ} (hz : 1≤‖z‖) (hw : 1≤‖w‖) :
    dist (intrinsicDirection z) (intrinsicDirection w)≤2*dist z w := by
  let s := ‖z‖
  let t := ‖w‖
  have hs : 0<s := zero_lt_one.trans_le hz
  have ht : 0<t := zero_lt_one.trans_le hw
  have hs' : (s:ℂ)≠0 := ofReal_ne_zero.mpr hs.ne'
  have ht' : (t:ℂ)≠0 := ofReal_ne_zero.mpr ht.ne'
  have he : intrinsicDirection z-intrinsicDirection w=
      (z-w)/(s:ℂ)+(w/(t:ℂ))*((t-s:ℝ):ℂ)/(s:ℂ) := by
    unfold intrinsicDirection
    change z/(s:ℂ)-w/(t:ℂ)=_
    push_cast
    field_simp
    ring
  rw [dist_eq_norm,dist_eq_norm,he]
  apply (norm_add_le _ _).trans
  simp only [norm_div,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos ht]
  have htEq : ‖w‖/t=1 := div_self ht.ne'
  rw [htEq,one_mul]
  have hB : |t-s|≤‖z-w‖ := by simpa [s,t,abs_sub_comm] using abs_norm_sub_norm_le z w
  have h₁ : ‖z-w‖/s≤‖z-w‖ := div_le_self (norm_nonneg _) hz
  have h₂ : |t-s|/s≤‖z-w‖ := (div_le_div_of_nonneg_right hB hs.le).trans h₁
  linarith

/-- Actual uniform small physical excursion side-triviality. The
physical image is a connected piece near its actual contact p in K;
its genuine ordinary endpoint labels are on one actual open marked
side. The conclusion is one common real side interval in the chosen
universal cover, so no hidden deck issue remains. -/
theorem actual_uniform_small_side_trivial {K Y : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hYK : Y⊆Kᶜ)
    (U : UniversalEnd Y (𝓝ˢ K) θ P h) (R : ReflectedOrdinaryEnd θ P h)
    {a b : ℝ} (hab : a<b) (hb1 : b<a+1) :
    ∃ δ>0,∀ p∈K,∀ {J L : Set ℝ} (β : ProperIdealPath h 0 0 J L),
      (∀ t∈Ioo (0:I) 1,P (β.path t)∈ball p δ)→
      R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo a b→
      R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo a b→
      ∃ n : ℤ,(β.path 0).re∈Ioo (a+n) (b+n)∧(β.path 1).re∈Ioo (a+n) (b+n) := by
  have hMarks : R.axisPhase a≠R.axisPhase b := by
    intro he
    obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he
    have hnpos : (0:ℤ)<n := by exact_mod_cast (show (0:ℝ)<(n:ℝ) from by linarith)
    have hn1 : n<1 := by exact_mod_cast (show (n:ℝ)<1 from by linarith)
    omega
  let sep := dist (R.axisPhase a) (R.axisPhase b)
  have hsep : 0<sep := dist_pos.mpr hMarks
  obtain ⟨r,hr,hOsc⟩ := actual_uniform_small_connected_exterior_oscillation E hK (sep/2) (half_pos hsep)
  obtain ⟨ε,hε,hFib⟩ := U.af.inj
  let τ := min R.ρ ε/2
  have hτ : 0<τ := half_pos (lt_min R.ρpos hε)
  have hτρ : τ<R.ρ := (half_lt_self (lt_min R.ρpos hε)).trans_le (min_le_left _ _)
  have hτε : τ<ε := (half_lt_self (lt_min R.ρpos hε)).trans_le (min_le_right _ _)
  have hτh : τ<h := hτρ.trans R.ρlt
  obtain ⟨O,hO,hP⟩ := U.onto (τ/2) (half_pos hτ)
  obtain ⟨W,hWo,hKW,hWO⟩ := mem_nhdsSet_iff_exists.mp hO
  obtain ⟨s,hs,hsub⟩ := hK.exists_thickening_subset_open hWo hKW
  let δ := min r s
  have hδ : 0<δ := lt_min hr hs
  refine ⟨δ,hδ,fun p hp J L β hβ hx hy=>?_⟩
  have hPhys : ∀ t∈Ioo (0:I) 1,P (β.path t)∈P '' S (τ/2) := by
    intro t ht
    have hW : P (β.path t)∈W := hsub (Metric.mem_thickening_iff.mpr
      ⟨p,hp,(mem_ball.mp (hβ t ht)).trans_le (min_le_right _ _)⟩)
    obtain ⟨z,hz,he⟩ := hP ⟨hWO hW,U.af.maps (β.interior t ht)⟩
    exact ⟨z,⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩,he⟩
  have hLow : ∀ t∈Ioo (0:I) 1,β.path t∈S R.ρ := fun t ht=>
    ⟨(β.interior t ht).1,(actual_lower_collar_capture U.af hτ hτε hτh hFib β hPhys t ht).2.trans hτρ⟩
  let D := P '' (β.path '' Ioo (0:I) 1)
  have hD : IsPreconnected D :=
    (isPreconnected_Ioo.image _ β.path.continuous.continuousOn).image _
      (U.af.diff.continuousOn.mono (by rintro z ⟨t,ht,rfl⟩;exact β.interior t ht))
  have hDK : D⊆Kᶜ∩ball p r := by
    rintro z ⟨w,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨hYK (U.af.maps (β.interior t ht)),ball_subset_ball (min_le_left _ _) (hβ t ht)⟩
  apply actual_low_excursion_same_marked_side R hab hb1 β hLow hx hy
  intro u hu v hv
  have hD₁ : P (β.path u)∈D := ⟨β.path u,⟨u,hu,rfl⟩,rfl⟩
  have hD₂ : P (β.path v)∈D := ⟨β.path v,⟨v,hv,rfl⟩,rfl⟩
  have ho := hOsc p hp D hD hDK _ hD₁ _ hD₂
  have he := intrinsicDirection_dist_le
    (le_of_lt (E.theta_maps (hDK hD₁).1)) (le_of_lt (E.theta_maps (hDK hD₂).1))
  exact he.trans_lt (by change 2*dist (θ (P (β.path u))) (θ (P (β.path v)))<sep;linarith)

end GeneralMultibrot.CanonicalFullContinuum
