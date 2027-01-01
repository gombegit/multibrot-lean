/- Uniform true horizontal-strip distances and physical analytic
path bridges. Degree-neutral Kurik BuT/BuY (pinned 1927e00). -/
module
public import GeneralMultibrot.ActualB10DiskBridge
public import GeneralMultibrot.CanonicalStripAutomorphism
public import GeneralMultibrot.SatelliteChainsAnalytic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 2500000

def sd (h:ℝ)(z w:ℂ):ℝ:=dd (cs h z) (cs h w)

lemma le_dd {z:ℂ}(hz:‖z‖<1):‖z‖≤dd 0 z:=by
  have h0:=norm_nonneg z
  rw[←Real.exp_le_exp,exp_dd_zero hz,Pick.E]
  have h1:=Real.add_one_le_exp (-‖z‖)
  have h2:Real.exp ‖z‖*Real.exp (-‖z‖)=1:=by rw[←Real.exp_add];simp
  have h3:=Real.exp_pos ‖z‖
  rw[le_div_iff₀ (by linarith)]
  nlinarith

lemma strip_move {H : ℝ} (hH : 0 < H) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f (ball 0 1) (S H)) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : ‖f z - f 0‖ ≤ H := by
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball1.2 (by linarith)
  have h := borelCaratheodory_zero (f := fun z => I * (f z - f 0)) (M := H) (R := 1) hH ((hf.sub_const _).const_mul _) (fun w hw => by
    have h1 := (hm hw).1; have h2 := (hm (mem_ball_self one_pos : (0 : ℂ) ∈ ball (0 : ℂ) 1)).2
    simp only [mem_ofPred_eq, mul_re, I_re, I_im, sub_im, zero_mul, one_mul, zero_sub]; linarith) one_pos hz' (by simp)
  rw [norm_mul, norm_I, one_mul] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg z]

/-- the map that moves the ring down -/
def dn (s : ℝ) (z : ℂ) : ℂ := z.re + (min z.im s : ℝ) * I

lemma dn_im (s : ℝ) (z : ℂ) : (dn s z).im = min z.im s := by simp [dn]
lemma dn_re (s : ℝ) (z : ℂ) : (dn s z).re = z.re := by simp [dn]
lemma dn_id {s : ℝ} {z : ℂ} (h : z.im ≤ s) : dn s z = z := by apply Complex.ext <;> simp [dn, h]
lemma dn_add (s : ℝ) (z : ℂ) (n : ℤ) : dn s (z + n) = dn s z + n := by apply Complex.ext <;> simp [dn]

/-- bounded distance in a strip, for points at bounded heights and bounded horizontal distance -/
lemma sd_bdd {τ x₀ a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : b < τ) : ∃ D : ℝ, ∀ z w : ℂ, z.im ∈ Icc a b → w.im ∈ Icc a b → |z.re - w.re| ≤ x₀ → sd τ z w ≤ D := by
  set Q : Set (ℂ × ℂ) := ((fun q : ℝ × ℝ => (q.2 * I : ℂ)) '' (Icc 0 0 ×ˢ Icc a b)) ×ˢ ((fun q : ℝ × ℝ => (q.1 + q.2 * I : ℂ)) '' (Icc (-x₀) x₀ ×ˢ Icc a b)) with hQ
  have cQ : IsCompact Q := ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).prod ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop))
  have mS : ∀ {z : ℂ}, z.im ∈ Icc a b → z ∈ S τ := fun h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have sQ : Q ⊆ S τ ×ˢ S τ := by
    rintro ⟨_, _⟩ ⟨⟨q, hq, rfl⟩, ⟨q', hq', rfl⟩⟩
    exact ⟨mS (by simpa using hq.2), mS (by simpa using hq'.2)⟩
  have cc := (cs_diff hτ).continuousOn
  have hc : ContinuousOn (fun x : ℂ × ℂ => sd τ x.1 x.2) Q := by
    have h1 : ContinuousOn (fun x : ℂ × ℂ => cs τ x.1) (S τ ×ˢ S τ) := cc.comp continuousOn_fst fun x hx => (mem_prod.1 hx).1
    have h2 : ContinuousOn (fun x : ℂ × ℂ => cs τ x.2) (S τ ×ˢ S τ) := cc.comp continuousOn_snd fun x hx => (mem_prod.1 hx).2
    exact (ContinuousOn.comp dd_continuousOn (h1.prodMk h2) fun x hx => ⟨cs_mem hτ (mem_prod.1 hx).1, cs_mem hτ (mem_prod.1 hx).2⟩).mono sQ
  obtain ⟨D, hD⟩ := cQ.bddAbove_image hc
  refine ⟨D, fun z w hz hw hzw => ?_⟩
  -- translation
  have tr : ∀ {u v : ℂ} (r : ℝ), u ∈ S τ → v ∈ S τ → sd τ (u + r) (v + r) ≤ sd τ u v := fun {u v} r hu hv =>
    by
      let G:=fun z:ℂ=>cs τ (ds τ z+(r:ℂ))
      have hM:MapsTo (fun z:ℂ=>ds τ z+(r:ℂ)) (ball 0 1) (S τ):=by
        intro z hz
        have H:=ds_mem hτ hz
        exact ⟨by simpa using H.1,by simpa using H.2⟩
      have hd:DifferentiableOn ℂ G (ball 0 1):=(cs_diff hτ).comp ((ds_diff τ).add_const _) hM
      have hm:MapsTo G (ball 0 1) (ball 0 1):=fun z hz=>cs_mem hτ (hM hz)
      have H:=dd_map hd hm (mem_ball1.1 (cs_mem hτ hu)) (mem_ball1.1 (cs_mem hτ hv))
      simpa [G,sd,ds_cs hτ hu,ds_cs hτ hv] using H
  have e1 : ((z.im : ℂ) * I) + (z.re : ℝ) = z := by apply Complex.ext <;> simp
  have e2 : (((w.re - z.re : ℝ) : ℂ) + w.im * I) + (z.re : ℝ) = w := by apply Complex.ext <;> simp
  have h1 := tr (u := (z.im : ℂ) * I) (v := ((w.re - z.re : ℝ) : ℂ) + w.im * I) z.re (mS (by simpa using hz)) (mS (by simpa using hw))
  rw [e1, e2] at h1
  refine h1.trans (hD ⟨(_, _), ⟨⟨(0, z.im), ⟨by simp, hz⟩, rfl⟩, ⟨(w.re - z.re, w.im), ⟨?_, hw⟩, rfl⟩⟩, rfl⟩)
  rw [abs_sub_comm] at hzw; exact abs_le.1 hzw

theorem strip_br {θ a₀ b₀ a b x₀ : ℝ} (h0 : 0 ≤ a₀) (h1 : a₀ < a) (h2 : b < b₀) (h3 : b₀ ≤ θ) (hab : a ≤ b) : ∃ Lb ≥ (0 : ℝ), ∀ (Φ B : ℂ → ℂ) (O : Set ℂ), DifferentiableOn ℂ Φ (ball 0 1) → DifferentiableOn ℂ B (S θ) → MapsTo B (S θ) (ball 0 1) →
    (∀ z ∈ S θ, a₀ < z.im → z.im < b₀ → Φ (B z) ∈ O) → ∀ z z' : ℂ, z.im ∈ Icc a b → z'.im ∈ Icc a b → |z.re - z'.re| ≤ x₀ → Br Φ O Lb (B z) (B z') := by
  set H := b₀ - a₀ with hH
  have H0 : 0 < H := by rw [hH]; linarith
  obtain ⟨D₁, hD⟩ := sd_bdd (τ := H) (x₀ := x₀) (a := a - a₀) (b := b - a₀) H0 (by linarith) (by linarith)
  refine ⟨max D₁ 0, le_max_right _ _, fun Φ B O hΦ hB hm hO z z' hz hz' hr => ?_⟩
  have ima : ∀ w : ℂ, (w - a₀ * I).im = w.im - a₀ := fun w => by simp
  have imp : ∀ w : ℂ, (w + a₀ * I).im = w.im + a₀ := fun w => by simp
  have low : ∀ {w : ℂ}, w.im ∈ Icc a b → w - a₀ * I ∈ S H := fun {w} hw => ⟨by rw [ima]; linarith [hw.1], by rw [ima]; linarith [hw.2]⟩
  have hi : ∀ {w : ℂ}, w ∈ S H → a₀ < (w + a₀ * I).im ∧ (w + a₀ * I).im < b₀ := fun {w} hw => by rw [imp]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hiS : ∀ {w : ℂ}, w ∈ S H → w + a₀ * I ∈ S θ := fun hw => ⟨h0.trans_lt (hi hw).1, (hi hw).2.trans_le h3⟩
  have cv : ∀ t ∈ Icc (0 : ℝ) 1, (z + (t : ℝ) * (z' - z)).im ∈ Icc a b := fun t ht => by
    have : (z + (t : ℝ) * (z' - z)).im = z.im + t * (z'.im - z.im) := by simp
    rw [this]; constructor <;> nlinarith [ht.1, ht.2, hz.1, hz.2, hz'.1, hz'.2]
  have inS : ∀ {w : ℂ}, w.im ∈ Icc a b → w ∈ S θ := fun hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have cg : ContinuousOn (fun t : ℝ => z + (t : ℝ) * (z' - z)) (Icc 0 1) := by fun_prop
  refine ⟨fun t => B (z + (t : ℝ) * (z' - z)), ⟨hB.continuousOn.comp cg fun t ht => inS (cv t ht), fun t ht => hm (inS (cv t ht)), by simp, by simp⟩, ?_⟩
  have key := bp_map (O := O) (L := max D₁ 0) (G := fun u => Φ (B (ds H u + a₀ * I))) (g := fun t : ℝ => cs H (z + (t : ℝ) * (z' - z) - a₀ * I))
    (hΦ.comp (hB.comp ((ds_diff H).add_const _) fun u hu => hiS (ds_mem H0 hu)) fun u hu => hm (hiS (ds_mem H0 hu))) (fun u hu => hO _ (hiS (ds_mem H0 hu)) (hi (ds_mem H0 hu)).1 (hi (ds_mem H0 hu)).2)
    ((cs_diff H0).continuousOn.comp (cg.sub continuousOn_const) fun t ht => low (cv t ht)) (fun t ht => cs_mem H0 (low (cv t ht))) (by
      refine le_trans ?_ (le_max_left _ _)
      have := hD (z - a₀ * I) (z' - a₀ * I) (by rw [ima]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩) (by rw [ima]; exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩) (by simpa using hr)
      simpa [sd] using this)
  refine key.congr fun t ht => ?_
  simp only [Function.comp]
  rw [ds_cs H0 (low (cv t ht)), sub_add_cancel]

/-- distances in a strip that is mapped to the disk -/
lemma strip_dd {θ a b : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hb : b < θ) : ∃ D₁ : ℝ, ∀ B : ℂ → ℂ, DifferentiableOn ℂ B (S θ) → MapsTo B (S θ) (ball 0 1) → ∀ C : ℝ, dd 0 (B ((θ / 2 : ℝ) * I)) ≤ C → ∀ h ∈ Icc a b, dd 0 (B (h * I)) ≤ C + D₁ := by
  obtain ⟨D₁, hD⟩ := sd_bdd (τ := θ) (x₀ := 0) (a := min a (θ / 2)) (b := max b (θ / 2)) hθ (by positivity) (max_lt hb (by linarith))
  refine ⟨D₁, fun B h1 h2 C hC h hh => ?_⟩
  have m1 : ((θ / 2 : ℝ) : ℂ) * I ∈ S θ := by constructor <;>simp [half_pos hθ,half_lt_self hθ]
  have m2 : ((h : ℂ) * I) ∈ S θ := by constructor <;>simp [show 0<h by linarith [hh.1],show h<θ by linarith [hh.2]]
  have e : dd (B ((θ / 2 : ℝ) * I)) (B (h * I)) ≤ sd θ ((θ / 2 : ℝ) * I) (h * I) := by
    have G : Self fun u => B (ds θ u) := ⟨h1.comp (ds_diff θ) fun u hu => ds_mem hθ hu, h2.comp fun u hu => ds_mem hθ hu⟩
    have H:=dd_map G.1 G.2 (mem_ball1.1 (cs_mem hθ m1)) (mem_ball1.1 (cs_mem hθ m2))
    change dd (B (ds θ (cs θ ((θ/2:ℝ)*I)))) (B (ds θ (cs θ ((h:ℂ)*I))))≤_ at H
    rw[ds_cs hθ m1,ds_cs hθ m2] at H
    exact H
  have f := hD ((θ / 2 : ℝ) * I) (h * I) (by simp) (by
    have : ((h : ℂ) * I).im = h := by simp
    rw [this]; exact ⟨(min_le_left _ _).trans hh.1, hh.2.trans (le_max_left _ _)⟩) (by simp)
  exact (dd_tri (by simp) (mem_ball1.1 (h2 m1)) (mem_ball1.1 (h2 m2))).trans (add_le_add hC (e.trans f))


end GeneralMultibrot.ActualB10BoundedPathClass
