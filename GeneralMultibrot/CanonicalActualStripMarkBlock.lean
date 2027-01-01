/-
Private general-degree Multibrot. A true simple vertical crosscut
of a universal strip blocks any proper lower-to-lower path whose
endpoint real coordinates straddle its lower mark. Exponential
uniformization makes the vertical upper endpoint negative and both
lower endpoints positive on the actual upper half-plane boundary.
The checked Jordan crosscut theorem gives real intersection.
This is the deck-sensitive prefix/side-cut step, without a radial
or LC approximation to the actual mark ray.
-/
module
public import GeneralMultibrot.CanonicalAlternatingCrosscuts
public import GeneralMultibrot.CanonicalProperIdealSlides
public import GeneralMultibrot.CanonicalOrdinaryCircleIntervals
public import GeneralMultibrot.CanonicalSideQuadMobius
public import GeneralMultibrot.TauCeti.Order.Interval.Set.Injective

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Strip exponential on the entire closed ideal-end convention:
on the lower line the value is positive real, strictly increasing
with the real coordinate, and on the upper line negative real. -/
lemma actual_strip_exp_lower {h : ℝ} (x : ℝ) :
    se h (x:ℂ)=(Real.exp (π*x/h):ℂ) := by
  simpa [se] using (Complex.ofReal_exp (π*x/h)).symm

/-- Alternating actual lower path and vertical cut: the real lower
mark lies strictly between its two true lower endpoints. -/
theorem actual_vertical_cut_blocks_lower_path {h : ℝ} (hh : 0<h)
    {J K L M : Set ℝ} (α : ProperIdealPath h 0 h J K) (β : ProperIdealPath h 0 0 L M)
    (hα : Injective α.path)
    (horder : (β.path 0).re<(α.path 0).re ∧ (α.path 0).re<(β.path 1).re) :
    ∃ s∈Ioo (0:I) 1,∃ t∈Ioo (0:I) 1,α.path s=β.path t := by
  let f := se h
  let a := -(Real.exp (π*(α.path 1).re/h))
  let b := Real.exp (π*(α.path 0).re/h)
  let c := Real.exp (π*(β.path 0).re/h)
  let d := Real.exp (π*(β.path 1).re/h)
  have hα0 : f (α.path 0)=(b:ℂ) := by
    have he : α.path 0=((α.path 0).re:ℂ) := by apply Complex.ext <;> simp [α.start.2]
    change se h (α.path 0)=(b:ℂ)
    rw [he,actual_strip_exp_lower]
  have hα1 : f (α.path 1)=(a:ℂ) := by
    have he : α.path 1=((α.path 1).re:ℂ)+h*Complex.I := by apply Complex.ext <;> simp [α.finish.2]
    change se h (α.path 1)=(a:ℂ)
    rw [he,se,exp_up hh]
  have hβ0 : f (β.path 0)=(c:ℂ) := by
    have he : β.path 0=((β.path 0).re:ℂ) := by apply Complex.ext <;> simp [β.start.2]
    change se h (β.path 0)=(c:ℂ)
    rw [he,actual_strip_exp_lower]
  have hβ1 : f (β.path 1)=(d:ℂ) := by
    have he : β.path 1=((β.path 1).re:ℂ) := by apply Complex.ext <;> simp [β.finish.2]
    change se h (β.path 1)=(d:ℂ)
    rw [he,actual_strip_exp_lower]
  have hf : Continuous f := (se_diff _).continuous
  let A₀ : Path (b:ℂ) (a:ℂ) := ⟨⟨f∘α.path,hf.comp α.path.continuous⟩,hα0,hα1⟩
  let A : Path (a:ℂ) (b:ℂ) := A₀.symm
  let B : Path (c:ℂ) (d:ℂ) := ⟨⟨f∘β.path,hf.comp β.path.continuous⟩,hβ0,hβ1⟩
  have ha : a<0 := neg_lt_zero.mpr (Real.exp_pos _)
  have hb : 0<b := Real.exp_pos _
  have hc : 0<c := Real.exp_pos _
  have hcb : c<b := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left horder.1 Real.pi_pos) hh)
  have hbd : b<d := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left horder.2 Real.pi_pos) hh)
  have haH : ∀ t∈Ioo (0:I) 1,0<(A₀ t).im := fun t ht=>se_maps hh (α.interior t ht)
  have hbH : ∀ t∈Ioo (0:I) 1,0<(B t).im := fun t ht=>se_maps hh (β.interior t ht)
  have haI : InjOn A₀ (Ioo (0:I) 1) := by
    intro u hu v hv he
    apply hα
    have heq := congrArg (sl h) he
    change sl h (se h (α.path u))=sl h (se h (α.path v)) at heq
    rwa [sl_se hh (α.interior u hu),sl_se hh (α.interior v hv)] at heq
  have hA₀ : Injective A₀ := by
    intro u v he
    have h0 : A₀ 0∉upperHP := by rw [A₀.source];simp [upperHP]
    have h1 : A₀ 1∉upperHP := by rw [A₀.target];simp [upperHP]
    rcases TauCeti.eq_or_eq_endpoints_of_notMem_of_forall_mem_Ioo h0 h1
      (fun t ht=>haH t ht) haI ⟨u.2.1,u.2.2⟩ ⟨v.2.1,v.2.2⟩ he with h|⟨hu,hv⟩|⟨hu,hv⟩
    · exact h
    · rw [hu,hv,A₀.source,A₀.target] at he
      exact False.elim ((ha.trans hb).ne (ofReal_injective he.symm))
    · rw [hu,hv,A₀.source,A₀.target] at he
      exact False.elim ((ha.trans hb).ne (ofReal_injective he))
  have hA : Injective A := hA₀.comp unitInterval.symm_bijective.injective
  have hAs : ∀ t∈Ioo (0:I) 1,0<(A t).im := by
    intro t ht
    have hT : unitInterval.symm t∈Ioo (0:I) 1 := by
      change 0<1-(t:ℝ) ∧ 1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ (show (0:ℝ)<(t:ℝ) from ht.1)⟩
    exact haH _ hT
  obtain ⟨s,hs,t,ht,he⟩ := alternating_halfplane_crosscuts (ha.trans hb)
    (ha.trans hc) hcb (fun he=>not_lt_of_ge he.2 hbd) A B hA hAs hbH
  have hs' : unitInterval.symm s∈Ioo (0:I) 1 := by
    change 0<1-(s:ℝ) ∧ 1-(s:ℝ)<1
    exact ⟨sub_pos.mpr hs.2,sub_lt_self _ (show (0:ℝ)<(s:ℝ) from hs.1)⟩
  refine ⟨unitInterval.symm s,hs',t,ht,?_⟩
  have heq := congrArg (sl h) he
  change sl h (se h (α.path (unitInterval.symm s)))=sl h (se h (β.path t)) at heq
  rwa [sl_se hh (α.interior _ hs'),sl_se hh (β.interior _ ht)] at heq

/-- A lower-to-lower proper path staying disjoint from all actual
vertical cuts at both endpoints of its original circular marked
side cannot reach another translated copy of that side. Applies
to fan-hop prefix/suffix slides without a small-diameter assumption. -/
theorem actual_marked_vertical_cuts_same_side {θ P : ℂ→ℂ} {h : ℝ}
    (hh : 0<h) (R : ReflectedOrdinaryEnd θ P h) {a b : ℝ} (hab : a<b) (hb1 : b<a+1)
    {J K : Set ℝ} (β : ProperIdealPath h 0 0 J K)
    (hx : R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo a b)
    (hy : R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo a b)
    (hCuts : ∀ n : ℤ,∃ A : ProperIdealPath h 0 h univ univ,
      (A.path 0).re=a+n ∧ Injective A.path ∧
      ∀ s∈Ioo (0:I) 1,∀ t∈Ioo (0:I) 1,A.path s≠β.path t) :
    ∃ n : ℤ,(β.path 0).re∈Ioo (a+n) (b+n)∧(β.path 1).re∈Ioo (a+n) (b+n) := by
  obtain ⟨x,hx,he⟩ := hx
  obtain ⟨y,hy,hf⟩ := hy
  obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he
  obtain ⟨m,hm⟩ := R.axisPhase_fibers.mp hf
  have hxN : (β.path 0).re∈Ioo (a+n) (b+n) := by rw [hn];exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hyM : (β.path 1).re∈Ioo (a+m) (b+m) := by rw [hm];exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  by_cases hnm : n=m
  · exact ⟨n,hxN,hnm.symm ▸ hyM⟩
  exfalso
  rcases lt_or_gt_of_ne hnm with hlt|hlt
  · obtain ⟨A,hA,hi,hD⟩ := hCuts m
    have hn1 : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (show n+1≤m by omega)
    obtain ⟨s,hs,t,ht,he⟩ := actual_vertical_cut_blocks_lower_path hh A β hi
      ⟨by rw [hA];linarith [hxN.2],hA ▸ hyM.1⟩
    exact hD s hs t ht he
  · obtain ⟨A,hA,hi,hD⟩ := hCuts n
    have hm1 : (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show m+1≤n by omega)
    let βr : ProperIdealPath h 0 0 K J :=
      ⟨⟨β.path∘unitInterval.symm,β.path.continuous.comp unitInterval.continuous_symm⟩,
        fun t ht=>β.interior (unitInterval.symm t) (by change 0<1-(t:ℝ)∧1-(t:ℝ)<1;exact ⟨sub_pos.mpr ht.2,sub_lt_self _ (show (0:ℝ)<(t:ℝ) from ht.1)⟩),
        by simpa using β.finish,by simpa using β.start⟩
    have hr0 : βr.path 0=β.path 1 := by simp [βr]
    have hr1 : βr.path 1=β.path 0 := by simp [βr]
    obtain ⟨s,hs,t,ht,he⟩ := actual_vertical_cut_blocks_lower_path hh A βr hi
      ⟨by rw [hr0,hA];linarith [hyM.2],
        by rw [hr1,hA];exact hxN.1⟩
    have ht' : unitInterval.symm t∈Ioo (0:I) 1 := by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ (show (0:ℝ)<(t:ℝ) from ht.1)⟩
    exact hD s hs _ ht' he

end GeneralMultibrot.CanonicalFullContinuum
