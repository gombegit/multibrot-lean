/- The missing marking at infinity for exact linked-center uniqueness.
A continuous family of actual d-th-root lifts retains uniform
asymptotic tangent 1 if its comparison family has tangent 1 and the
initial lift has tangent 1. This applies to the three genuine compact
point-pushing stages and to every further relative QC pullback.
No choice of a new deck root is made along the homotopy. -/
module
public import GeneralMultibrot.ActualPrimitiveGlobalMovingRootLift
public import Mathlib.Algebra.Polynomial.Roots
public import GeneralMultibrot.TauCeti.Analysis.Complex.IsolatedZero
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
set_option autoImplicit false
set_option maxHeartbeats 3500000
local notation "I" => Icc (0:ℝ) 1

def TangentOne (H:ℂ→ℂ):Prop:=
  ∀ε:ℝ,0<ε→∃R:ℝ,0<R∧∀z:ℂ,R<‖z‖→‖H z/z-1‖<ε

def UniformTangentOne (H:ℝ × ℂ→ℂ):Prop:=
  ∀ε:ℝ,0<ε→∃R:ℝ,0<R∧∀t∈I,∀z:ℂ,R<‖z‖→‖H (t,z)/z-1‖<ε

theorem actual_uniform_tangent_one_slice {H:ℝ × ℂ→ℂ}(hH:UniformTangentOne H)
    {t:ℝ}(ht:t∈I):TangentOne (fun z=>H (t,z)):=by
  intro ε hε
  obtain ⟨R,hR,h⟩:=hH ε hε
  exact ⟨R,hR,h t ht⟩

private theorem root_gap {d:ℕ}(hd:0<d):
    ∃δ:ℝ,0<δ∧∀w:ℂ,w^d=1→w≠1→δ≤‖w-1‖:=by
  classical
  let S:Set ℂ:={w|w^d=1∧w≠1}
  have hPol:(Polynomial.X^d-1:Polynomial ℂ)≠0:=by
    intro h
    have he:=congrArg (fun P:Polynomial ℂ=>P.coeff d) h
    rw[Polynomial.coeff_sub,Polynomial.coeff_X_pow,Polynomial.coeff_one,if_pos rfl,
      if_neg hd.ne',Polynomial.coeff_zero] at he
    norm_num at he
  have hFin:S.Finite:=(Polynomial.finite_setOfPred_isRoot hPol).subset
    (fun w hw=>by have h:=hw.1;simpa[Polynomial.IsRoot,h])
  rcases S.eq_empty_or_nonempty with hE|hN
  · refine ⟨1,one_pos,?_⟩
    intro w hw hne
    have hs:w∈S:=⟨hw,hne⟩
    rw[hE] at hs
    exact False.elim hs
  · obtain ⟨w,hw,hMin⟩:=hFin.exists_minimalFor (fun z:ℂ=>‖z-1‖) S hN
    refine ⟨‖w-1‖,norm_pos_iff.2 (sub_ne_zero.2 hw.2),?_⟩
    intro z hz hn
    rcases le_total ‖w-1‖ ‖z-1‖ with h|h
    · exact h
    · exact hMin ⟨hz,hn⟩ h

/-- Small power errors alone do not determine a root. Continuity
from the actual normalized initial lift determines the correct root
on the entire moving parameter interval. -/
theorem actual_root_lift_uniform_tangent_from_power {d:ℕ}(hd:0<d)
    {R:ℝ × ℂ→ℂ}(hR:ContinuousOn R (I×ˢuniv))
    (h0:TangentOne (fun z=>R (0,z)))
    (hPow:∀ε:ℝ,0<ε→∃r:ℝ,0<r∧∀t∈I,∀z:ℂ,r<‖z‖→‖(R (t,z)/z)^d-1‖<ε):
    UniformTangentOne R:=by
  intro ε hε
  obtain ⟨g,hg,hGap⟩:=root_gap hd
  let η:=min (ε/2) (g/2)
  have hη:0<η:=lt_min (half_pos hε) (half_pos hg)
  have hηε:η<ε:=(min_le_left _ _).trans_lt (half_lt_self hε)
  have hηg:η<g:=(min_le_right _ _).trans_lt (half_lt_self hg)
  have hNo:∀w∈sphere (1:ℂ) η,w^d-1≠0:=by
    intro w hw he
    have hp:w^d=1:=sub_eq_zero.1 he
    have hNe:w≠1:=ne_of_mem_sphere hw hη.ne'
    have h:=hGap w hp hNe
    rw[←dist_eq_norm,mem_sphere.1 hw] at h
    exact (not_le_of_gt hηg) h
  obtain ⟨δ,hδ,hMin⟩:=TauCeti.exists_pos_le_norm_of_mem_sphere
    (show ContinuousOn (fun w:ℂ=>w^d-1) (sphere (1:ℂ) η) by fun_prop) hNo
  obtain ⟨r₁,hr₁,hInit⟩:=h0 η hη
  obtain ⟨r₂,hr₂,hSmall⟩:=hPow δ hδ
  refine ⟨max r₁ r₂,hr₁.trans_le (le_max_left _ _),?_⟩
  intro t ht z hz
  have hz₁:r₁<‖z‖:=(le_max_left _ _).trans_lt hz
  have hz₂:r₂<‖z‖:=(le_max_right _ _).trans_lt hz
  let f:ℝ→ℝ:=fun s=>‖R (s,z)/z-1‖
  have hFc:ContinuousOn f I:=
    ((hR.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu=>⟨hu,mem_univ z⟩)).div_const z |>.sub continuousOn_const).norm
  have hInit':f 0<η:=hInit z hz₁
  have hft:f t<η:=by
    by_contra! h
    obtain ⟨u,hu,he⟩:=intermediate_value_Icc ht.1
      (hFc.mono (Icc_subset_Icc_right ht.2)) (show η∈Icc (f 0) (f t) from ⟨hInit'.le,h⟩)
    have huI:u∈I:=⟨hu.1,hu.2.trans ht.2⟩
    have hw:R (u,z)/z∈sphere (1:ℂ) η:=mem_sphere.2 (by rw[dist_eq_norm];exact he)
    exact not_lt_of_ge (hMin _ hw) (hSmall u huI z hz₂)
  exact hft.trans hηε

theorem actual_moving_polynomial_lift_uniform_tangent {d:ℕ}(hd:0<d)
    {a:ℂ}{b:ℝ→ℂ}(hb:ContinuousOn b I){H R:ℝ × ℂ→ℂ}
    (hH:UniformTangentOne H)(hR:ContinuousOn R (I×ˢuniv))
    (hR0:TangentOne (fun z=>R (0,z)))
    (hEq:∀t∈I,∀z:ℂ,criticalIter d (b t) (R (t,z))=H (t,criticalIter d a z)):
    UniformTangentOne R:=by
  apply actual_root_lift_uniform_tangent_from_power hd hR hR0
  intro ε hε
  obtain ⟨r,hr,hFar⟩:=hH (ε/4) (by positivity)
  obtain ⟨B,hB⟩:=(isCompact_Icc.image_of_continuousOn hb).isBounded.exists_norm_le
  have hB0:0≤B:=(norm_nonneg (b 0)).trans (hB _ (mem_image_of_mem b (by simp)))
  let M:=max (1+r+‖a‖) (4*(‖a‖+B+1)/ε+‖a‖+1)
  have hM:0<M:=by dsimp[M];exact lt_of_lt_of_le (by positivity:0<1+r+‖a‖) (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro t ht z hz
  have hz1:1<‖z‖:=lt_of_le_of_lt (by dsimp[M];exact (by linarith[norm_nonneg a]:1≤1+r+‖a‖).trans (le_max_left _ _)) hz
  have hz0:z≠0:=norm_ne_zero_iff.1 (ne_of_gt (zero_lt_one.trans hz1))
  let Z:=‖z‖^d
  have hNZ:0<Z:=pow_pos (zero_lt_one.trans hz1) _
  have hZ:‖z‖≤Z:=by
    dsimp[Z]
    simpa using (pow_le_pow_right₀ hz1.le (show 1≤d by omega))
  have hZM:M<Z:=hz.trans_le hZ
  have hZA:‖a‖<Z:=lt_of_le_of_lt ((by linarith:‖a‖≤1+r+‖a‖).trans (le_max_left (1+r+‖a‖) _)) hZM
  let w:=criticalIter d a z
  have hwlo:Z≤‖w‖+‖a‖:=by
    have h:=norm_sub_le w a
    rw[show w-a=z^d by simp[w,criticalIter],norm_pow] at h
    exact h
  have hwhi:‖w‖≤2*Z:=by
    have h:=norm_add_le (z^d) a
    rw[norm_pow] at h
    dsimp[w,criticalIter]
    exact h.trans (by dsimp[Z] at hZA ⊢;linarith)
  have hwr:r<‖w‖:=by
    have h:1+r+‖a‖<Z:=(le_max_left _ _).trans_lt hZM
    linarith
  have hw0:w≠0:=norm_ne_zero_iff.1 (ne_of_gt (hr.trans hwr))
  have hError:‖H (t,w)-w‖<(ε/4)*‖w‖:=by
    rw[show H (t,w)-w=(H (t,w)/w-1)*w by field_simp[hw0],norm_mul]
    exact mul_lt_mul_of_pos_right (hFar t ht w hwr) (hr.trans hwr)
  have hDiff:‖a-b t‖≤‖a‖+B:=(norm_sub_le _ _).trans (add_le_add le_rfl (hB _ (mem_image_of_mem b ht)))
  have hLast:‖a‖+B<ε*Z/4:=by
    have h:4*(‖a‖+B+1)/ε+‖a‖+1<Z:=(le_max_right _ _).trans_lt hZM
    have h':4*(‖a‖+B+1)/ε<Z:=by linarith[norm_nonneg a]
    have h'' := (div_lt_iff₀ hε).1 h'
    nlinarith
  have he:(R (t,z))^d=H (t,w)-b t:=by
    exact eq_sub_of_add_eq (hEq t ht z)
  have hAl:(R (t,z)/z)^d-1=(H (t,w)-w+(a-b t))/z^d:=by
    rw[div_pow,he]
    dsimp[w,criticalIter]
    field_simp[hz0]
    <;> ring
  rw[hAl,norm_div,norm_pow]
  refine (div_lt_iff₀ hNZ).2 ?_
  calc
    ‖H (t,w)-w+(a-b t)‖≤‖H (t,w)-w‖+‖a-b t‖:=norm_add_le _ _
    _<(ε/4)*‖w‖+(‖a‖+B):=add_lt_add_of_lt_of_le hError hDiff
    _<ε*Z:=by nlinarith[mul_le_mul_of_nonneg_left hwhi (by positivity:0≤ε/4)]

end GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
