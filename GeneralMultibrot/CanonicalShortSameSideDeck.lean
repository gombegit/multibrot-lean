/-
Private general-degree Multibrot. A short genuine low ordinary
excursion landing at the same marked circular side at both endpoints
has no hidden full turn. If two real deck intervals differed, the
actual continuous lifted angular coordinate would pass TWO distinct
boundary mark phases. A small connected-image bound excludes this.
-/
module
public import GeneralMultibrot.CanonicalExactCuspMarks
public import GeneralMultibrot.CanonicalProperIdealSlides
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
set_option maxHeartbeats 1800000

/-- Exact normalized direction of the actual reflected logarithm. -/
lemma intrinsicDirection_exp (z : ℂ) : intrinsicDirection (exp z)=exp ((z.im:ℂ)*Complex.I) := by
  have he : exp z=exp (z.re:ℂ)*exp ((z.im:ℂ)*Complex.I) := by rw [←exp_add,re_add_im]
  rw [intrinsicDirection,norm_exp,he,ofReal_exp,mul_comm,mul_div_cancel_right₀ _ (exp_ne_zero _)]

/-- Any two actual endpoint coordinates in one circular side of two
distinct marks have translates of the same real ideal interval. If a
continuous lifted angle between them has oscillation smaller than
the two mark phase separation, the translates must be the SAME. -/
theorem actual_short_same_side_same_turn {θ P : ℂ→ℂ} {h : ℝ}
    (R : ReflectedOrdinaryEnd θ P h) {a b x y : ℝ}
    (hab : a<b) (hb1 : b<a+1)
    (hx : R.axisPhase x∈R.axisPhase '' Ioo a b)
    (hy : R.axisPhase y∈R.axisPhase '' Ioo a b)
    (g : C(I,ℝ)) (h0 : g 0=R.b x) (h1 : g 1=R.b y)
    (hSmall : ∀ s∈Ioo (0:I) 1,∀ t∈Ioo (0:I) 1,
      dist (exp ((g s:ℂ)*Complex.I)) (exp ((g t:ℂ)*Complex.I)) <
        dist (R.axisPhase a) (R.axisPhase b)) :
    ∃ n : ℤ,x∈Ioo (a+n) (b+n)∧y∈Ioo (a+n) (b+n) := by
  obtain ⟨x',hx',he⟩ := hx
  obtain ⟨y',hy',hf⟩ := hy
  obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he
  obtain ⟨m,hm⟩ := R.axisPhase_fibers.mp hf
  have hxN : x∈Ioo (a+n) (b+n) := by rw [hn];exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
  have hyM : y∈Ioo (a+m) (b+m) := by rw [hm];exact ⟨by linarith [hy'.1],by linarith [hy'.2]⟩
  have intervals {u v : ℝ} {j k : ℤ} (hu : u∈Ioo (a+j) (b+j))
      (hv : v∈Ioo (a+k) (b+k)) (hjk : j<k) :
      u<b+j∧b+j<a+k∧a+k<v := by
    refine ⟨hu.2,?_,hv.1⟩
    have hh : (j:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show j+1≤k by omega)
    linarith
  have hit {w : ℝ} (hw : min (g 0) (g 1)<w) (hw' : w<max (g 0) (g 1)) :
      ∃ t∈Ioo (0:I) 1,g t=w := by
    have hpre : IsPreconnected (range g) := isPreconnected_range g.continuous
    have hwR : w∈range g := hpre.ordConnected.uIcc_subset (mem_range_self 0) (mem_range_self 1)
      ⟨hw.le,hw'.le⟩
    obtain ⟨t,ht⟩ := hwR
    have ht0 : t≠0 := by
      intro he
      subst t
      rw [←ht] at hw hw'
      rcases le_total (g 0) (g 1) with h|h
      · exact (not_lt_of_ge (min_eq_left h).ge) hw
      · exact (not_lt_of_ge (max_eq_left h).le) hw'
    have ht1 : t≠1 := by
      intro he
      subst t
      rw [←ht] at hw hw'
      rcases le_total (g 0) (g 1) with h|h
      · exact (not_lt_of_ge (max_eq_right h).le) hw'
      · exact (not_lt_of_ge (min_eq_right h).ge) hw
    exact ⟨t,⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),lt_of_le_of_ne t.2.2 ht1⟩,ht⟩
  by_cases hnm : n=m
  · exact ⟨n,hxN,hnm.symm ▸ hyM⟩
  exfalso
  rcases lt_or_gt_of_ne hnm with hh|hh
  · obtain ⟨hxb,hba,hay⟩ := intervals hxN hyM hh
    have hYX : g 1<g 0 := by rw [h0,h1];exact R.ba (hxb.trans (hba.trans hay))
    have hbG : g 1<R.b (b+n) := by rw [h1];exact R.ba (hba.trans hay)
    have hGb : R.b (b+n)<g 0 := by rw [h0];exact R.ba hxb
    have haG : g 1<R.b (a+m) := by rw [h1];exact R.ba hay
    have hGa : R.b (a+m)<g 0 := by rw [h0];exact R.ba (hxb.trans hba)
    obtain ⟨s,hs,he⟩ := hit (by rw [min_eq_right hYX.le];exact hbG) (by rw [max_eq_left hYX.le];exact hGb)
    obtain ⟨t,ht,hf⟩ := hit (by rw [min_eq_right hYX.le];exact haG) (by rw [max_eq_left hYX.le];exact hGa)
    have h := hSmall s hs t ht
    rw [he,hf] at h
    change dist (R.axisPhase (b+n)) (R.axisPhase (a+m)) < dist (R.axisPhase a) (R.axisPhase b) at h
    rw [R.axisPhase_period b n,R.axisPhase_period a m,dist_comm (R.axisPhase b) (R.axisPhase a)] at h
    exact (lt_irrefl _) h
  · obtain ⟨hyb,hba,hax⟩ := intervals hyM hxN hh
    have hXY : g 0<g 1 := by rw [h0,h1];exact R.ba (hyb.trans (hba.trans hax))
    have haG : g 0<R.b (a+n) := by rw [h0];exact R.ba hax
    have hGa : R.b (a+n)<g 1 := by rw [h1];exact R.ba (hyb.trans hba)
    have hbG : g 0<R.b (b+m) := by rw [h0];exact R.ba (hba.trans hax)
    have hGb : R.b (b+m)<g 1 := by rw [h1];exact R.ba hyb
    obtain ⟨s,hs,he⟩ := hit (by rw [min_eq_left hXY.le];exact haG) (by rw [max_eq_right hXY.le];exact hGa)
    obtain ⟨t,ht,hf⟩ := hit (by rw [min_eq_left hXY.le];exact hbG) (by rw [max_eq_right hXY.le];exact hGb)
    have h := hSmall s hs t ht
    rw [he,hf] at h
    change dist (R.axisPhase (a+n)) (R.axisPhase (b+m)) < dist (R.axisPhase a) (R.axisPhase b) at h
    rw [R.axisPhase_period a n,R.axisPhase_period b m] at h
    exact (lt_irrefl _) h

/-- True low ideal path through an actual reflected peripheral chart:
small ordinary directions force the exact same real side interval.
This is the deck-sensitive topological part of the tiny-excursion
argument; no equality of arbitrary physical boundary limits assumed. -/
theorem actual_low_excursion_same_marked_side {θ P : ℂ→ℂ} {h : ℝ}
    (R : ReflectedOrdinaryEnd θ P h) {a b : ℝ} (hab : a<b) (hb1 : b<a+1)
    {J K : Set ℝ} (β : ProperIdealPath h 0 0 J K)
    (hLow : ∀ t∈Ioo (0:I) 1,β.path t∈S R.ρ)
    (hStart : R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo a b)
    (hEnd : R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo a b)
    (hSmall : ∀ s∈Ioo (0:I) 1,∀ t∈Ioo (0:I) 1,
      dist (intrinsicDirection (θ (P (β.path s)))) (intrinsicDirection (θ (P (β.path t))))<
        dist (R.axisPhase a) (R.axisPhase b)) :
    ∃ n : ℤ,(β.path 0).re∈Ioo (a+n) (b+n)∧(β.path 1).re∈Ioo (a+n) (b+n) := by
  let g : C(I,ℝ) := ⟨fun t=>(R.L (β.path t)).im,continuous_im.comp (R.Lc.comp β.path.continuous)⟩
  have he {t : I} (ht : (β.path t).im=0) : β.path t=((β.path t).re:ℂ) := by
    apply Complex.ext <;> simp [ht]
  have h0 : g 0=R.b (β.path 0).re := by
    change (R.L (β.path 0)).im=_
    rw [he β.start.2,R.ax]
    simp
  have h1 : g 1=R.b (β.path 1).re := by
    change (R.L (β.path 1)).im=_
    rw [he β.finish.2,R.ax]
    simp
  have hE {t : I} (ht : t∈Ioo (0:I) 1) :
      intrinsicDirection (θ (P (β.path t)))=exp ((g t:ℂ)*Complex.I) := by
    rw [←R.le _ (β.interior t ht),←R.Le (hLow t ht),intrinsicDirection_exp]
    rfl
  exact actual_short_same_side_same_turn R hab hb1 hStart hEnd g h0 h1
    (fun s hs t ht=>by rw [←hE hs,←hE ht];exact hSmall s hs t ht)

end GeneralMultibrot.CanonicalFullContinuum
