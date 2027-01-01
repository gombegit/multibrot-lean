/- A compact vertical slab internal to an open actual chart admits a
strictly enlarged closed rectangle. Only finitely many horizontal
levels touch the contour family at the clean center label, and the two
horizontal edges can be chosen outside that finite set. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Order.Interval.Set.Infinite
@[expose] public section
noncomputable section
open Set Metric Complex
namespace GeneralMultibrot.ActualALCleanLabelRectangle
set_option maxHeartbeats 700000
theorem actual_clean_label_rectangle
    (O:Set ℂ)(hO:IsOpen O)(x a b:ℝ)(hab:a≤b)
    (hSlab:∀y∈Icc a b,(x:ℂ)+(y:ℂ)*I∈O)
    (C:Set ℝ)(hFin:∀l r:ℝ,(∀y∈Icc l r,(x:ℂ)+(y:ℂ)*I∈O)→
      (C∩Icc l r).Finite):
    ∃l r δ:ℝ,l<a∧b<r∧0<δ∧l∉C∧r∉C∧
      (Icc (x-δ) (x+δ) ×ℂ Icc l r)⊆O:=by
  let K:Set ℂ:={x} ×ℂ Icc a b
  have hK:IsCompact K:=isCompact_singleton.reProdIm isCompact_Icc
  have hKO:K⊆O:=by
    intro z hz
    have hh: z.re=x∧z.im∈Icc a b:=by simpa [K,Complex.mem_reProdIm] using hz
    have hEq:z=(x:ℂ)+(z.im:ℂ)*I:=by rw [←hh.1,Complex.re_add_im]
    rw [hEq]
    exact hSlab _ hh.2
  obtain ⟨e,he,hE⟩:=hK.exists_cthickening_subset_open hO hKO
  let δ:=e/4
  have hd:0<δ:=by dsimp [δ];positivity
  have hRect:(Icc (x-δ) (x+δ) ×ℂ Icc (a-δ) (b+δ))⊆O:=by
    intro z hz
    obtain ⟨hX,hY⟩:=Complex.mem_reProdIm.1 hz
    let y:=max a (min b z.im)
    have hy:y∈Icc a b:=⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
    let w:ℂ:=(x:ℂ)+(y:ℂ)*I
    have hw:w∈K:=by simp [K,w,Complex.mem_reProdIm,hy]
    have hX':|z.re-x|≤δ:=abs_le.2 ⟨by linarith [hX.1],by linarith [hX.2]⟩
    have hY':|z.im-y|≤δ:=by
      dsimp [y]
      by_cases h₁:z.im<a
      · rw [min_eq_right (le_trans h₁.le hab),max_eq_left h₁.le]
        exact abs_le.2 ⟨by linarith [hY.1],by linarith⟩
      · by_cases h₂:b<z.im
        · rw [min_eq_left h₂.le,max_eq_right hab]
          exact abs_le.2 ⟨by linarith,by linarith [hY.2]⟩
        · rw [min_eq_right (le_of_not_gt h₂),max_eq_right (le_of_not_gt h₁)]
          simp [hd.le]
    have hDiff:z-w=((z.re-x:ℝ):ℂ)+((z.im-y:ℝ):ℂ)*I:=by
      apply Complex.ext <;> simp [w]
    have hDist:dist z w≤e:=by
      rw [dist_eq_norm,hDiff]
      calc
        ‖((z.re-x:ℝ):ℂ)+((z.im-y:ℝ):ℂ)*I‖≤
            ‖((z.re-x:ℝ):ℂ)‖+‖((z.im-y:ℝ):ℂ)*I‖:=norm_add_le _ _
        _=|z.re-x|+|z.im-y|:=by rw [norm_mul,Complex.norm_I,mul_one];simp only [Complex.norm_real,Real.norm_eq_abs]
        _≤e:=by dsimp [δ] at hX' hY';linarith
    exact hE (mem_cthickening_of_dist_le z w e K hw hDist)
  have hVert:∀t∈Icc (a-δ) (b+δ),(x:ℂ)+(t:ℂ)*I∈O:=by
    intro t ht
    apply hRect
    exact Complex.mem_reProdIm.2 ⟨by simpa using (show x∈Icc (x-δ) (x+δ) from ⟨by linarith,by linarith⟩),by simpa using ht⟩
  have hF:=hFin (a-δ) (b+δ) hVert
  have hl:∃l∈Ioo (a-δ) a,l∉C:=by
    by_contra hn
    push_neg at hn
    have hSub:Ioo (a-δ) a⊆C∩Icc (a-δ) (b+δ):=by
      intro t ht
      exact ⟨hn t ht,ht.1.le,by linarith [ht.2]⟩
    exact (Ioo_infinite (by linarith : a-δ<a)) (hF.subset hSub)
  have hr:∃r∈Ioo b (b+δ),r∉C:=by
    by_contra hn
    push_neg at hn
    have hSub:Ioo b (b+δ)⊆C∩Icc (a-δ) (b+δ):=by
      intro t ht
      exact ⟨hn t ht,by linarith [ht.1],ht.2.le⟩
    exact (Ioo_infinite (by linarith : b<b+δ)) (hF.subset hSub)
  obtain ⟨l,hl,hln⟩:=hl
  obtain ⟨r,hr,hrn⟩:=hr
  refine ⟨l,r,δ,hl.2,hr.1,hd,hln,hrn,?_⟩
  intro z hz
  obtain ⟨hX,hY⟩:=Complex.mem_reProdIm.1 hz
  exact hRect (Complex.mem_reProdIm.2 ⟨hX,hl.1.le.trans hY.1,hY.2.trans hr.2.le⟩)
end GeneralMultibrot.ActualALCleanLabelRectangle
