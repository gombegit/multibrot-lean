/-  The actual deeper piece lies in the unique ancestor disk by
period divisibility and literal nesting. This permits recursive
filling while keeping every previous/local piece map unchanged. -/
module
public import GeneralMultibrot.ActualB14SidePhysicalChildCardBound
public import GeneralMultibrot.ActualB14PieceQcFillLocalUniformBound
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3500000

lemma actual_side_period_divides {p:ℕ→ℕ}{l b:ℕ}{δ:ℝ}(B:ActualSideCombinatorics p l b δ)
    {m n:ℕ}(h:m≤n):p m∣p n:=by
  induction n,h using Nat.le_induction with
  | base=>exact dvd_rfl
  | succ k hk ih=>exact ih.trans (B.dvd k)

/-- Every physical point in a depth t piece sits inside the
unit disk of its literal ancestor j, including j=t. -/
theorem actual_side_ancestor_disk_containment {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l b:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l b δ)(S:ActualSideMetrics hd c p l r Λ R C δ)
    (hr:1<r)(hΛ:r≤Λ)(j t:ℕ)(hjt:j≤t)(i:ℕ)(hi:i<p (l*t)){z:ℂ}
    (hz:Λ*‖S.χ t i z‖<r):‖S.χ j (i%p (l*j)) z‖<1:=by
  have hΛ1:1≤Λ:=hr.le.trans hΛ
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  induction t,hjt using Nat.le_induction generalizing i with
  | base=>
    rw[Nat.mod_eq_of_lt hi]
    by_contra! h
    have he:=mul_le_mul_of_nonneg_left h (zero_lt_one.trans_le hΛ1).le
    linarith
  | succ t hjt ih=>
    have hχ:‖S.χ (t+1) i z‖<r:=(le_mul_of_one_le_left (norm_nonneg _) hΛ1).trans_lt hz
    have hn:=S.nest t i hi z hχ
    have hk:i%p (l*t)<p (l*t):=Nat.mod_lt _ (side_period_pos B _)
    have hInd:=ih (i%p (l*t)) hk (hn.trans_lt (hr'.trans hr))
    have hdvd:=actual_side_period_divides B (Nat.mul_le_mul_left l hjt)
    simpa only[Nat.mod_mod_of_dvd _ hdvd] using hInd

/-- A point with unscaled norm below r at a genuinely deeper
level belongs to the strict unit disk of each earlier ancestor. -/
theorem actual_side_ancestor_from_unscaled {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l b:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l b δ)(S:ActualSideMetrics hd c p l r Λ R C δ)
    (hr:1<r)(hΛ:r≤Λ){j t i:ℕ}(hjt:j<t)(hi:i<p (l*t)){z:ℂ}
    (hz:‖S.χ t i z‖<r):‖S.χ j (i%p (l*j)) z‖<1:=by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have hju:j≤u:=by omega
  have h:=S.nest u i hi z hz
  have hSmall:Λ*‖S.χ u (i%p (l*u)) z‖<r:=h.trans_lt (by
    have he:1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
    exact he.trans hr)
  have hA:=actual_side_ancestor_disk_containment B S hr hΛ j u hju (i%p (l*u))
    (Nat.mod_lt _ (side_period_pos B _)) hSmall
  simpa only[Nat.mod_mod_of_dvd _ (actual_side_period_divides B (Nat.mul_le_mul_left l hju))] using hA

/-- A child piece lies in its physical parent's prescribed own
subdisk; the comparison may use the child map there unchanged. -/
theorem actual_side_descendant_piece_inside_child {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l b:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l b δ)(S:ActualSideMetrics hd c p l r Λ R C δ)
    (hr:1<r)(hΛ:r≤Λ){j t i:ℕ}(hjt:j<t)(hi:i<p (l*t)):
    actualSideChartChildPiece p l S.χ r Λ t i⊆{z:ℂ|‖S.χ (j+1) (i%p (l*(j+1))) z‖<1}:=
  fun z hz=>actual_side_ancestor_disk_containment B S hr hΛ (j+1) t hjt i hi hz.1

theorem actual_side_descendant_last_inside_child {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l b:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l b δ)(S:ActualSideMetrics hd c p l r Λ R C δ)
    (hr:1<r)(hΛ:r≤Λ){j t i:ℕ}(hjt:j<t)(hi:i<p (l*t)):
    actualSideChartLastPiece d c p l S.χ S.ρ r Λ t i⊆{z:ℂ|‖S.χ (j+1) (i%p (l*(j+1))) z‖<1}:=
  fun z hz=>actual_side_ancestor_disk_containment B S hr hΛ (j+1) t hjt i hi hz.1

/-- Actual ordinary physical chart match is a conformal germ at
all points of the wider annular collar used by the radial seam. -/
theorem actual_side_ordinary_chart_local_bound {A Q:ℂ≃ₜℂ}{r Λ:ℝ}
    (hA:DifferentiableOn ℂ A {z|1/r<Λ*‖A z‖∧‖A z‖<r})
    (hQ:DifferentiableOn ℂ Q {z|1/r<Λ*‖Q z‖∧‖Q z‖<r})
    {z:ℂ}(hz:1/r<Λ*‖A z‖)(hz':‖A z‖<r):BoundedLocalQC (Q.symm∘A) z 2:=by
  let U:={z:ℂ|1/r<Λ*‖A z‖∧‖A z‖<r}
  let V:={z:ℂ|1/r<Λ*‖Q z‖∧‖Q z‖<r}
  let W:={w:ℂ|1/r<Λ*‖w‖∧‖w‖<r}
  have hU:IsOpen U:=(isOpen_lt continuous_const (continuous_const.mul A.continuous.norm)).inter (isOpen_lt A.continuous.norm continuous_const)
  have hV:IsOpen V:=(isOpen_lt continuous_const (continuous_const.mul Q.continuous.norm)).inter (isOpen_lt Q.continuous.norm continuous_const)
  have hE:Q '' V=W:=by
    ext w;constructor
    · rintro ⟨x,hx,rfl⟩;exact hx
    · intro hw;exact ⟨Q.symm w,by change 1/r<Λ*‖Q (Q.symm w)‖∧‖Q (Q.symm w)‖<r;rw [Q.apply_symm_apply]; exact hw,Q.apply_symm_apply w⟩
  have hInv:=DifferentiableOn.invFunOn hQ hV Q.injective.injOn
  rw[hE] at hInv
  have hQi:DifferentiableOn ℂ Q.symm W:=hInv.congr (by
    intro w hw
    have hv:Q.symm w∈V:=by change 1/r<Λ*‖Q (Q.symm w)‖∧‖Q (Q.symm w)‖<r;rw [Q.apply_symm_apply]; exact hw
    exact (Q.injective.injOn.leftInvOn_invFunOn hv).symm.trans (congrArg (invFunOn Q V) (Q.apply_symm_apply w)))
  have hF:DifferentiableOn ℂ (Q.symm∘A) U:=hQi.comp hA (fun x hx=>hx)
  exact actual_holomorphic_local_QC_two hU hF ⟨hz,hz'⟩ (ProperExterior.deriv_ne_zero_of_injOn hU hF
    (Q.symm.injective.comp A.injective).injOn ⟨hz,hz'⟩)

end GeneralMultibrot.ActualB14PieceQc
