/-
Private general-degree Multibrot. S5 width product unconditionally
from four actual complete, relatively open, connected flower ideal
arcs in the common star disk and their actual alternation. Rectangle
existence is constructed from exact entire ordinary labels.
-/
module
public import GeneralMultibrot.ActualDiskRealLabels

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCircleAlternation
open GeneralMultibrot.ActualDiskMarkedWidth GeneralMultibrot.ActualDiskRectangleExistence GeneralMultibrot.ActualDiskRealLabels
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualLinkedCircleWidth
set_option maxHeartbeats 2400000

/-- A complete actual reflected ideal arc is a true circle side. -/
theorem circle_side_of_actual_arc {l r:ℝ}(hlr:l<r){J:ℝ→ℂ}
    (hC:ContinuousOn J (Ioo l r))(hN:∀s∈Ioo l r,‖J s‖=1)
    (hO:∀s∈Ioo l r,∃W:Set ℂ,IsOpen W∧J s∈W∧W∩{z:ℂ|‖z‖=1}⊆J '' Ioo l r) :
    CircleSide (J '' Ioo l r) := by
  refine ⟨(nonempty_Ioo.2 hlr).image _,isPreconnected_Ioo.image _ hC,?_,?_⟩
  · rintro z ⟨s,hs,rfl⟩;exact hN s hs
  · rintro z ⟨s,hs,rfl⟩;exact hO s hs

/-- The exact both-sides nonconnection imposed by genuine alternation. -/
theorem linked_sides_nonconnection {A B C D:Set ℂ}(hOrder:LinkedDiskSides A B C D)
    {a b c d:ℂ}(ha:a∈A)(hb:b∈B)(hc:c∈C)(hd:d∈D) :
    (∀J:Set ℂ,IsPreconnected J→J⊆sphere (0:ℂ) 1→a∈J→b∈J→c∉J→d∉J→False) ∧
    (∀J:Set ℂ,IsPreconnected J→J⊆sphere (0:ℂ) 1→c∈J→d∈J→a∉J→b∉J→False) := by
  obtain ⟨α,β,γ,δ,hα,hβ,hγ,hδ,hαβ,hαγ,hαδ,hβ1,hγ1,hδ1,hO⟩:=hOrder a ha b hb c hc d hd
  subst a;subst b;subst c;subst d
  have hα1:phaseAngle (α+1)=phaseAngle α:=by simpa only [Int.cast_one] using phaseAngle_add_int α (1:ℤ)
  constructor
  · intro J hJ hS h1 h3 h2 h4
    rcases hO with ⟨hβγ,hγδ⟩|⟨hδγ,hγβ⟩
    · exact no_connected_alternating_phases hαβ hβγ hγδ hδ1 hJ hS h1 h3 h2 h4
    · exact no_connected_alternating_phases hαδ hδγ hγβ hβ1 hJ hS h1 h3 h4 h2
  · intro J hJ hS h2 h4 h1 h3
    rcases hO with ⟨hβγ,hγδ⟩|⟨hδγ,hγβ⟩
    · exact no_connected_alternating_phases hβγ hγδ hδ1 (by linarith) hJ hS h2 h4 h3 (by rw [hα1];exact h1)
    · exact no_connected_alternating_phases hδγ hγβ hβ1 (by linarith) hJ hS h4 h2 h3 (by rw [hα1];exact h1)

/-- Two whole true opposite side arcs have a genuine exact marked
conformal rectangle. Its real interval labels omit a pole in the
third side and are strictly separated by the fourth open side. -/
theorem actual_opposite_circle_rectangle {A B C D:Set ℂ}
    (HA:CircleSide A)(HB:CircleSide B)(HC:CircleSide C)(HD:CircleSide D)
    (hAC:Disjoint A C)(hBC:Disjoint B C)(hAD:Disjoint A D)(hBD:Disjoint B D)(hCD:Disjoint C D)
    (hNo:∀a∈A,∀b∈B,∀p∈C,∀q∈D,∀J:Set ℂ,
      IsPreconnected J→J⊆sphere (0:ℂ) 1→a∈J→b∈J→p∉J→q∉J→False) :
    ∃ W F G,FullMarkedDiskRectangle W A B F G := by
  obtain ⟨p,hpC⟩:=HC.nonempty
  obtain ⟨q,hqD⟩:=HD.nonempty
  have hp:=HC.norm p hpC
  have hq:=HD.norm q hqD
  have hqp:q≠p:=fun he=>disjoint_left.1 hCD hpC (he ▸ hqD)
  let X:=realLabels p A
  let Y:=realLabels p B
  obtain ⟨hXe,hXlt,hXi⟩:=actual_side_real_interval hp HA HC hAC hpC
  obtain ⟨hYe,hYlt,hYi⟩:=actual_side_real_interval hp HB HC hBC hpC
  change X=Ioo (sInf X) (sSup X) at hXe
  change Y=Ioo (sInf Y) (sSup Y) at hYe
  change sInf X<sSup X at hXlt
  change sInf Y<sSup Y at hYlt
  change realMark p '' Ioo (sInf X) (sSup X)=A at hXi
  change realMark p '' Ioo (sInf Y) (sSup Y)=B at hYi
  have hXN:X.Nonempty:=hXe.symm ▸ nonempty_Ioo.2 hXlt
  have hYN:Y.Nonempty:=hYe.symm ▸ nonempty_Ioo.2 hYlt
  let r:ℝ:=(toHP p q).re
  have hqEq:realMark p r=q:=(realMark_toHP hp hq hqp).2
  obtain ⟨O,hO,hqO,hOD⟩:=HD.openSide q hqD
  have hrN:realMark p ⁻¹' O∈𝓝 r:=(realMark_continuous p).continuousAt.tendsto (hO.mem_nhds (hqEq.symm ▸ hqO))
  obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.1 hrN
  have hGap(t:ℝ)(ht:t∈ball r ε):realMark p t∈D:=hOD ⟨hBall ht,realMark_norm hp t⟩
  have hXaway(t:ℝ)(ht:t∈X):ε≤|t-r|:=le_of_not_gt fun h=>disjoint_left.1 hAD ht (hGap t (by rw [mem_ball,Real.dist_eq];exact h))
  have hYaway(t:ℝ)(ht:t∈Y):ε≤|t-r|:=le_of_not_gt fun h=>disjoint_left.1 hBD ht (hGap t (by rw [mem_ball,Real.dist_eq];exact h))
  have hStraddle(x:ℝ)(hx:x∈X)(y:ℝ)(hy:y∈Y):(x<r∧r<y)∨(y<r∧r<x):=by
    by_contra hn
    have hxne:x≠r:=by
      intro he
      have hh:=hXaway x hx
      rw [he,sub_self,abs_zero] at hh
      exact (not_le_of_gt hε) hh
    have hyne:y≠r:=by
      intro he
      have hh:=hYaway y hy
      rw [he,sub_self,abs_zero] at hh
      exact (not_le_of_gt hε) hh
    have hSide:(x<r∧y<r)∨(r<x∧r<y):=by
      rcases lt_or_gt_of_ne hxne with h|h <;> rcases lt_or_gt_of_ne hyne with h'|h'
      · exact Or.inl ⟨h,h'⟩
      · exact (hn (Or.inl ⟨h,h'⟩)).elim
      · exact (hn (Or.inr ⟨h',h⟩)).elim
      · exact Or.inr ⟨h,h'⟩
    let J:=realMark p '' Icc (min x y) (max x y)
    have hJ:IsPreconnected J:=isPreconnected_Icc.image _ (realMark_continuous p).continuousOn
    have hJS:J⊆sphere (0:ℂ) 1:=by rintro z ⟨t,ht,rfl⟩;exact mem_sphere_zero_iff_norm.2 (realMark_norm hp t)
    have hxJ:realMark p x∈J:=⟨x,⟨min_le_left _ _,le_max_left _ _⟩,rfl⟩
    have hyJ:realMark p y∈J:=⟨y,⟨min_le_right _ _,le_max_right _ _⟩,rfl⟩
    have hpJ:p∉J:=by rintro ⟨t,ht,he⟩;exact realMark_ne_p hp t he
    have hqJ:q∉J:=by
      rintro ⟨t,ht,he⟩
      have htr:t=r:=by
        have he':toHP p (realMark p t)=toHP p q:=congrArg (toHP p) he
        rw [toHP_realMark hp t] at he'
        exact congrArg Complex.re he'
      subst t
      rcases hSide with h|h
      · exact (not_le_of_gt (max_lt_iff.2 h)) ht.2
      · exact (not_le_of_gt (lt_min h.1 h.2)) ht.1
    exact hNo _ hx _ hy p hpC q hqD J hJ hJS hxJ hyJ hpJ hqJ
  obtain ⟨x,hx⟩:=hXN
  obtain ⟨y,hy⟩:=hYN
  have hXN:X.Nonempty:=⟨x,hx⟩
  have hYN:Y.Nonempty:=⟨y,hy⟩
  have hSep:sSup Y<sInf X∨sSup X<sInf Y:=by
    rcases hStraddle x hx y hy with ⟨hxr,hry⟩|⟨hyr,hrx⟩
    · right
      have hXL:sSup X≤r-ε:=csSup_le hXN (fun t ht=>by
        have hh:t<r:=(hStraddle t ht y hy).elim And.left (fun h=>False.elim (not_lt_of_gt hry h.1))
        have hA:=hXaway t ht
        rw [abs_of_neg (sub_neg.2 hh)] at hA
        linarith)
      have hYL:r+ε≤sInf Y:=le_csInf hYN (fun t ht=>by
        have hh:r<t:=(hStraddle x hx t ht).elim And.right (fun h=>False.elim (not_lt_of_gt hxr h.2))
        have hA:=hYaway t ht
        rw [abs_of_pos (sub_pos.2 hh)] at hA
        linarith)
      exact hXL.trans_lt ((show r-ε<r+ε by linarith).trans_le hYL)
    · left
      have hYL:sSup Y≤r-ε:=csSup_le hYN (fun t ht=>by
        have hh:t<r:=(hStraddle x hx t ht).elim (fun h=>False.elim (not_lt_of_gt hrx h.1)) And.left
        have hA:=hYaway t ht
        rw [abs_of_neg (sub_neg.2 hh)] at hA
        linarith)
      have hXL:r+ε≤sInf X:=le_csInf hXN (fun t ht=>by
        have hh:r<t:=(hStraddle t ht y hy).elim (fun h=>False.elim (not_lt_of_gt hyr h.2)) And.right
        have hA:=hXaway t ht
        rw [abs_of_pos (sub_pos.2 hh)] at hA
        linarith)
      exact hYL.trans_lt ((show r-ε<r+ε by linarith).trans_le hXL)
  obtain ⟨W,F,G,H⟩:=actual_disk_rectangle_from_real_intervals hp hXlt hYlt hSep
  rw [hXi,hYi] at H
  exact ⟨W,F,G,H⟩

/-- Realization of both linked dipoles by genuine conformal rectangles;
no assumed rectangle existence, no truncated ideal interval. -/
theorem actual_linked_circle_rectangles {A B C D:Set ℂ}
    (HA:CircleSide A)(HB:CircleSide B)(HC:CircleSide C)(HD:CircleSide D)
    (hAB:Disjoint A B)(hAC:Disjoint A C)(hAD:Disjoint A D)
    (hBC:Disjoint B C)(hBD:Disjoint B D)(hCD:Disjoint C D)
    (hOrder:LinkedDiskSides A B C D) :
    ∃ W V F G P Q,FullMarkedDiskRectangle W A B F G∧FullMarkedDiskRectangle V C D P Q := by
  obtain ⟨W,F,G,H⟩:=actual_opposite_circle_rectangle HA HB HC HD hAC hBC hAD hBD hCD
    (fun a ha b hb c hc d hd=>(linked_sides_nonconnection hOrder ha hb hc hd).1)
  obtain ⟨V,P,Q,K⟩:=actual_opposite_circle_rectangle HC HD HA HB hAC.symm hAD.symm hBC.symm hBD.symm hAB
    (fun c hc d hd a ha b hb=>(linked_sides_nonconnection hOrder ha hb hc hd).2)
  exact ⟨W,V,F,G,P,Q,H,K⟩

/-- Actual S5 physical width product from the full actual ordinary
flower-side arcs and their intrinsic alternation. -/
theorem actual_linked_circle_physical_width {A B C D:Set ℂ}
    (HA:CircleSide A)(HB:CircleSide B)(HC:CircleSide C)(HD:CircleSide D)
    (hAB:Disjoint A B)(hAC:Disjoint A C)(hAD:Disjoint A D)
    (hBC:Disjoint B C)(hBD:Disjoint B D)(hCD:Disjoint C D)
    (hOrder:LinkedDiskSides A B C D) {p:ℂ→ℂ}
    (Pd:DifferentiableOn ℂ p disk)(Pne:∀z∈disk,deriv p z≠0)
    (Γ Δ:Set (Curve PathI ℂ))
    (hΓ:∀γ∈Γ,SmoothDiskMarkedSide p Pd A B γ)
    (hΔ:∀γ∈Δ,SmoothDiskMarkedSide p Pd C D γ):
    width volume Γ*width volume Δ≤1 := by
  obtain ⟨W,V,F,G,P,Q,H,K⟩:=actual_linked_circle_rectangles HA HB HC HD hAB hAC hAD hBC hBD hCD hOrder
  exact actual_linked_physical_disk_width H K Pd Pne Γ Δ hΓ hΔ hOrder

/-- Direct bridge from the previously proved actual parametrized
flower ideal side alternation to the exact linked-side relation. -/
theorem linked_from_parametric_actual_alternation {J₁ J₂ J₃ J₄:ℝ→ℂ}{A₁ A₂ A₃ A₄:Set ℝ}
    (hAlt:∀s∈A₁,∀t∈A₂,∀u∈A₃,∀v∈A₄,
      ∃α β γ δ:ℝ,phaseAngle α=J₁ s∧phaseAngle β=J₂ t∧phaseAngle γ=J₃ u∧phaseAngle δ=J₄ v∧
        α<β∧α<γ∧α<δ∧β<α+1∧γ<α+1∧δ<α+1∧
        ((β<γ∧γ<δ)∨(δ<γ∧γ<β))) :
    LinkedDiskSides (J₁ '' A₁) (J₃ '' A₃) (J₂ '' A₂) (J₄ '' A₄) := by
  rintro _ ⟨s,hs,rfl⟩ _ ⟨u,hu,rfl⟩ _ ⟨t,ht,rfl⟩ _ ⟨v,hv,rfl⟩
  exact hAlt s hs t ht u hu v hv

/-- Ordinary physical W3 for actual subcurves in the same coordinate.
This permits an AL arc to overflow a genuine star-disk crossing piece
rather than equal the entire crossing piece. -/
theorem width_le_of_actual_subcurves {Γ Λ:Set (Curve PathI ℂ)}
    (hSub:∀γ∈Γ,∃β∈Λ,Subcurve γ β) :
    width volume Γ≤width volume Λ := by
  unfold width
  refine le_iInf fun ρ=>?_
  exact iInf_le_of_le ⟨ρ.1,⟨ρ.2.1,fun γ hγ=>by
    obtain ⟨β,hβ,hS⟩:=hSub γ hγ
    exact (ρ.2.2 β hβ).trans (subcurve_length_le hS ρ.2.1)⟩⟩ le_rfl

/-- Linked width bound also when each longer true arc contains an
actual smooth proper lifted disk crossing subcurve. -/
theorem actual_linked_circle_overflow_width {A B C D:Set ℂ}
    (HA:CircleSide A)(HB:CircleSide B)(HC:CircleSide C)(HD:CircleSide D)
    (hAB:Disjoint A B)(hAC:Disjoint A C)(hAD:Disjoint A D)
    (hBC:Disjoint B C)(hBD:Disjoint B D)(hCD:Disjoint C D)
    (hOrder:LinkedDiskSides A B C D) {p:ℂ→ℂ}
    (Pd:DifferentiableOn ℂ p disk)(Pne:∀z∈disk,deriv p z≠0)
    (Γ Δ:Set (Curve PathI ℂ))
    (hΓ:∀γ∈Γ,∃β,Subcurve γ β∧SmoothDiskMarkedSide p Pd A B β)
    (hΔ:∀γ∈Δ,∃β,Subcurve γ β∧SmoothDiskMarkedSide p Pd C D β):
    width volume Γ*width volume Δ≤1 := by
  let Γ':Set (Curve PathI ℂ):={β|SmoothDiskMarkedSide p Pd A B β}
  let Δ':Set (Curve PathI ℂ):={β|SmoothDiskMarkedSide p Pd C D β}
  have hΓw:width volume Γ≤width volume Γ':=width_le_of_actual_subcurves (fun γ hγ=>by
    obtain ⟨β,hβ,hS⟩:=hΓ γ hγ;exact ⟨β,hS,hβ⟩)
  have hΔw:width volume Δ≤width volume Δ':=width_le_of_actual_subcurves (fun γ hγ=>by
    obtain ⟨β,hβ,hS⟩:=hΔ γ hγ;exact ⟨β,hS,hβ⟩)
  exact (mul_le_mul' hΓw hΔw).trans
    (actual_linked_circle_physical_width HA HB HC HD hAB hAC hAD hBC hBD hCD hOrder Pd Pne Γ' Δ' (fun _ h=>h) (fun _ h=>h))

end GeneralMultibrot.ActualLinkedCircleWidth
