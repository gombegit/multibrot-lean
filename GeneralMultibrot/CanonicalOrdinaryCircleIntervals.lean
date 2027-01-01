/-
Private general-degree Multibrot. The actual reflected ordinary
logarithm parametrizes the entire intrinsic circle with exact
integer deck fibers; its opposite ordinary real side intervals
are exactly the two circle components between mark phases.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryLiftTransfer
public import GeneralMultibrot.PrimitiveExteriorSeparation

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PrimitiveExteriorSeparation (no_integer_turn)
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)

namespace ReflectedOrdinaryEnd
variable {θ P : ℂ→ℂ} {h : ℝ} (R : ReflectedOrdinaryEnd θ P h)

def axisPhase (x : ℝ) : ℂ := exp ((R.b x:ℂ)*I)

lemma axisPhase_norm (x : ℝ) : ‖R.axisPhase x‖=1 := by
  rw [axisPhase,norm_exp]
  simp [mul_re]

lemma axisPhase_strip (x : ℝ) : R.axisPhase x=stripExp (0,R.b x/(2*π)) := by
  unfold axisPhase stripExp
  congr 1
  apply Complex.ext
  · simp [stripComplex]
  · simp [stripComplex,mul_im]
    field_simp [Real.pi_ne_zero]

lemma b_int_shift (x : ℝ) (n : ℤ) : R.b (x+n)=R.b x-(n:ℝ)*(2*π) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x+((n:ℝ)+1)=x+(n:ℝ)+1 by ring,R.bp,ih]
    ring
  | pred n ih =>
    have he := R.bp (x+(-n-1:ℤ))
    push_cast at he ih ⊢
    rw [show x+(-(n:ℝ)-1)+1=x+(-(n:ℝ)) by ring,ih] at he
    linarith

/-- Exact actual ordinary phase deck fibers. -/
theorem axisPhase_fibers {x y : ℝ} : R.axisPhase x=R.axisPhase y↔∃ n : ℤ,y=x+n := by
  rw [R.axisPhase_strip,R.axisPhase_strip]
  constructor
  · intro h
    obtain ⟨_,n,hn⟩ := (stripExp_fibers _ _ 0 0).mp h
    have he : R.b y=R.b x+(n:ℝ)*(2*π) := by
      have hp : 0<2*π := Real.two_pi_pos
      field_simp [hp.ne'] at hn
      linarith
    refine ⟨-n,R.ba.injective ?_⟩
    rw [R.b_int_shift,Int.cast_neg,he]
    ring
  · rintro ⟨n,rfl⟩
    apply (stripExp_fibers _ _ 0 0).mpr
    refine ⟨rfl,-n,?_⟩
    rw [R.b_int_shift,Int.cast_neg]
    field_simp [Real.pi_ne_zero]
    ring

lemma axisPhase_period (x : ℝ) (n : ℤ) : R.axisPhase (x+n)=R.axisPhase x :=
  ((R.axisPhase_fibers).mpr ⟨n,rfl⟩).symm

/-- Every genuine intrinsic phase has an actual ordinary AF label. -/
theorem axisPhase_onto_sphere {w : ℂ} (hw : ‖w‖=1) :
    ∃ x : ℝ,R.axisPhase x=w := by
  obtain ⟨q,hq,hqw⟩ := stripExp_onto (norm_pos_iff.mp (hw.symm ▸ one_pos))
  rw [hw,Real.log_one] at hq
  obtain ⟨x,hx⟩ := R.b_surj (2*π*q.2)
  refine ⟨x,?_⟩
  rw [R.axisPhase_strip,hx,show (2*π*q.2)/(2*π)=q.2 by field_simp [Real.pi_ne_zero]]
  exact hq ▸ hqw

/-- The actual ordinary AF coordinate sends opposite unwrapped
intervals onto the two complementary mark-free circle arcs. The
entire pair of marks and all integer turns are preserved. -/
theorem actual_axis_phase_interval_partition {a b : ℝ} (hab : a<b) (hb : b<a+1) :
    let S := R.axisPhase '' Ioo a b
    let T := R.axisPhase '' Ioo b (a+1)
    IsPreconnected S∧IsPreconnected T∧S.Nonempty∧T.Nonempty∧Disjoint S T∧
      S∪T=sphere (0:ℂ) 1\{R.axisPhase a,R.axisPhase b} := by
  dsimp only
  have hc : Continuous R.axisPhase := continuous_exp.comp
    ((continuous_ofReal.comp R.bc).mul continuous_const)
  refine ⟨isPreconnected_Ioo.image _ hc.continuousOn,isPreconnected_Ioo.image _ hc.continuousOn,
    (nonempty_Ioo.mpr hab).image _, (nonempty_Ioo.mpr hb).image _,?_,?_⟩
  · rw [disjoint_left]
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he.symm
    exact no_integer_turn (hx.2.trans hy.1) (by linarith [hx.1,hy.2]) n hn
  · ext z;constructor
    · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
      · refine ⟨mem_sphere_zero_iff_norm.mpr (R.axisPhase_norm _),?_⟩
        rintro (he|he)
        · obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he.symm
          exact no_integer_turn hx.1 (hx.2.trans hb) n hn
        · obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he
          exact no_integer_turn hx.2 (by linarith [hx.1,hb]) n hn
      · refine ⟨mem_sphere_zero_iff_norm.mpr (R.axisPhase_norm _),?_⟩
        rintro (he|he)
        · obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he.symm
          exact no_integer_turn (hab.trans hx.1) hx.2 n hn
        · obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he.symm
          exact no_integer_turn hx.1 (by linarith [hx.2,hab]) n hn
    · intro hz
      obtain ⟨x,hx⟩ := R.axisPhase_onto_sphere (mem_sphere_zero_iff_norm.mp hz.1)
      obtain ⟨n,hn,hn'⟩ := shifted_fundamental a x
      let y := x-(n:ℝ)
      have hya : a≤y := by dsimp [y];linarith
      have hy1 : y<a+1 := by dsimp [y];push_cast at hn';linarith
      have hyz : R.axisPhase y=z := by
        have he := R.axisPhase_period y n
        rw [show y+(n:ℝ)=x by dsimp [y];ring] at he
        exact he.symm.trans hx
      have hya' : a<y := by
        by_contra hn'
        have he : y=a := le_antisymm (le_of_not_gt hn') hya
        exact hz.2 (Or.inl (by rw [he] at hyz;exact hyz.symm))
      rcases lt_trichotomy y b with h|h|h
      · exact Or.inl ⟨y,⟨hya',h⟩,hyz⟩
      · exact False.elim (hz.2 (Or.inr (by rw [h] at hyz;exact hyz.symm)))
      · exact Or.inr ⟨y,⟨h,hy1⟩,hyz⟩

end ReflectedOrdinaryEnd
end GeneralMultibrot.CanonicalFullContinuum
