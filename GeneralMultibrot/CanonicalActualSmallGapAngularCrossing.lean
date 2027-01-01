/-
Private general-degree Multibrot. Real ordinary direction crossing
for low lifted physical gaps: crossing two distinct true mark rays
forces a positive oscillation of the actual intrinsic exterior
coordinate along the gap. This is the analytic part of the
finite-essential-gap proof independent of any local connectivity.
-/
module
public import GeneralMultibrot.CanonicalActualSmallExcursionTrivial
public import GeneralMultibrot.CanonicalActualPairedMarksNoCross

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal

/-- A real mark strictly between the true two endpoint strip
coordinates is crossed by the actual ordinary argument of the
short physical lifted path (not necessarily by real part of the
path itself). -/
theorem actual_low_path_crossed_ordinary_phase {θ P:ℂ→ℂ} {h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h)
    {J K:Set ℝ} (β:ProperIdealPath h 0 0 J K)
    (hLow:∀ t∈Ioo (0:I) 1,β.path t∈S R.ρ)
    {a:ℝ} (ha:a∈Ioo (min (β.path 0).re (β.path 1).re) (max (β.path 0).re (β.path 1).re)) :
    ∃ t∈Ioo (0:I) 1,intrinsicDirection (θ (P (β.path t)))=R.axisPhase a := by
  let g : C(I,ℝ) := ⟨fun t=>(R.L (β.path t)).im,continuous_im.comp (R.Lc.comp β.path.continuous)⟩
  have he {t:I} (ht:(β.path t).im=0) : β.path t=((β.path t).re:ℂ) :=
    Complex.ext (by simp) (by simp [ht])
  have h0:g 0=R.b (β.path 0).re := by
    change (R.L (β.path 0)).im=_
    rw [he β.start.2,R.ax];simp
  have h1:g 1=R.b (β.path 1).re := by
    change (R.L (β.path 1)).im=_
    rw [he β.finish.2,R.ax];simp
  have hg : R.b a∈Ioo (min (g 0) (g 1)) (max (g 0) (g 1)) := by
    rw [h0,h1]
    rcases le_total (β.path 0).re (β.path 1).re with hh|hh
    · rw [min_eq_left hh,max_eq_right hh] at ha
      rw [min_eq_right (R.ba.antitone hh),max_eq_left (R.ba.antitone hh)]
      exact ⟨R.ba ha.2,R.ba ha.1⟩
    · rw [min_eq_right hh,max_eq_left hh] at ha
      rw [min_eq_left (R.ba.antitone hh),max_eq_right (R.ba.antitone hh)]
      exact ⟨R.ba ha.2,R.ba ha.1⟩
  have hc : IsPreconnected (range g) := isPreconnected_range g.continuous
  obtain ⟨t,ht⟩ := hc.ordConnected.uIcc_subset (mem_range_self 0) (mem_range_self 1)
    (show R.b a∈uIcc (g 0) (g 1) from ⟨hg.1.le,hg.2.le⟩)
  have ht0 : t≠0 := by
    intro he'
    subst t
    rw [←ht] at hg
    rcases le_total (g 0) (g 1) with hh|hh
    · exact (not_lt_of_ge (min_eq_left hh).ge) hg.1
    · exact (not_lt_of_ge (max_eq_left hh).le) hg.2
  have ht1 : t≠1 := by
    intro he'
    subst t
    rw [←ht] at hg
    rcases le_total (g 0) (g 1) with hh|hh
    · exact (not_lt_of_ge (max_eq_right hh).le) hg.2
    · exact (not_lt_of_ge (min_eq_right hh).ge) hg.1
  have htI : t∈Ioo (0:I) 1 := ⟨lt_of_le_of_ne t.2.1 ht0.symm,lt_of_le_of_ne t.2.2 ht1⟩
  refine ⟨t,htI,?_⟩
  rw [←R.le _ (β.interior t htI),←R.Le (hLow t htI),intrinsicDirection_exp]
  change exp ((g t:ℂ)*Complex.I)=R.axisPhase a
  rw [ht]
  rfl

/-- Uniform physical direction oscillation below distinct finite
mark phase separation means at most one ordinary phase class of
marks intervenes between the two actual lifted endpoint coordinates. -/
theorem actual_low_path_at_most_one_mark_phase {θ P:ℂ→ℂ} {h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h) {C:Set ℂ} {ε:ℝ}
    (hSep:∀ a∈C,∀ b∈C,a≠b→ε≤dist a b)
    {J K:Set ℝ} (β:ProperIdealPath h 0 0 J K)
    (hLow:∀ t∈Ioo (0:I) 1,β.path t∈S R.ρ)
    (hOsc:∀ s∈Ioo (0:I) 1,∀ t∈Ioo (0:I) 1,
      dist (intrinsicDirection (θ (P (β.path s)))) (intrinsicDirection (θ (P (β.path t))))<ε) :
    ∀ a b:ℝ,R.axisPhase a∈C→R.axisPhase b∈C→
      a∈Ioo (min (β.path 0).re (β.path 1).re) (max (β.path 0).re (β.path 1).re)→
      b∈Ioo (min (β.path 0).re (β.path 1).re) (max (β.path 0).re (β.path 1).re)→
      R.axisPhase a=R.axisPhase b := by
  intro a b ha hb hA hB
  by_contra! hn
  obtain ⟨s,hs,hS⟩:=actual_low_path_crossed_ordinary_phase R β hLow hA
  obtain ⟨t,ht,hT⟩:=actual_low_path_crossed_ordinary_phase R β hLow hB
  have h:=hOsc s hs t ht
  rw [hS,hT] at h
  exact (not_lt_of_ge (hSep _ ha _ hb hn)) h

end GeneralMultibrot.CanonicalFullContinuum
