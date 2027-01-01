/-
Private general-degree Multibrot. Exact countable subadditivity of
physical proper-curve width, for arbitrary genuine parameter measure.
Adapted from Kaarel Kurik, MLC/PwA.lean W2 (pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0).
Uses actual summed-square Borel metrics rather than adding lengths.
-/
module
public import GeneralMultibrot.ParametricWidth

@[expose] public section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.ParametricWidth
set_option maxHeartbeats 1500000
variable {J X:Type*}[TopologicalSpace J][MeasurableSpace J][BorelSpace J][TopologicalSpace X][MeasurableSpace X]

/-- Monotonicity for actual physical families. -/
theorem actual_width_mono {ν:Measure X}{Γ Δ:Set (Curve J X)}(h:Γ⊆Δ):width ν Γ≤width ν Δ:=by
  unfold width
  exact le_iInf fun ρ=>width_le_area ⟨ρ.2.1,fun γ hγ=>ρ.2.2 γ (h hγ)⟩

/-- Exact countable family subadditivity. This works on arbitrary
positive-time physical curve parameter spaces, not only Euclidean
curves with artificially included endpoints. -/
theorem actual_width_iUnion_le {ι:Type*}[Countable ι](ν:Measure X)(Γ:ι→Set (Curve J X)):
    width ν (⋃ i,Γ i)≤∑'i,width ν (Γ i):=by
  classical
  by_cases hS:∑'i,width ν (Γ i)=⊤
  · rw [hS];exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _=>?_
  obtain ⟨δ,hδ,hδs⟩:=ENNReal.exists_pos_sum_of_countable (ε:=ε) (by exact_mod_cast hε.ne') ι
  have h1:∀i,∃ρ,admissible (Γ i) ρ∧∫⁻z,ρ z^2 ∂ν<width ν (Γ i)+δ i:=fun i=>by
    have h:width ν (Γ i)<width ν (Γ i)+δ i:=ENNReal.lt_add_right (ne_top_of_tsum_ne_top hS i) (by exact_mod_cast (hδ i).ne')
    rw [width,iInf_lt_iff] at h
    obtain ⟨ρ,hρ⟩:=h
    exact ⟨ρ.val,ρ.prop,hρ⟩
  choose ρ hρ hρa using h1
  have he:∀z,((∑'i,ρ i z^2)^(1/2:ℝ))^2=∑'i,ρ i z^2:=fun z=>by
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
  let g:X→ℝ≥0∞:=fun z=>(∑'i,ρ i z^2)^(1/2:ℝ)
  have hg:Measurable g:=(Measurable.tsum fun i=>(hρ i).1.pow_const 2).pow_const _
  have hAdm:admissible (⋃i,Γ i) g:=by
    refine ⟨hg,?_⟩
    intro γ hγ
    obtain ⟨i,hi⟩:=mem_iUnion.mp hγ
    refine ((hρ i).2 γ hi).trans (lintegral_mono fun t=>?_)
    change ρ i (γ.path t)≤(∑'j,ρ j (γ.path t)^2)^(1/2:ℝ)
    calc
      ρ i (γ.path t)=(ρ i (γ.path t)^2)^(1/2:ℝ):=by rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
      _≤_:=by gcongr;exact le_tsum (f:=fun j=>ρ j (γ.path t)^2) i
  refine (width_le_area hAdm).trans ?_
  change (∫⁻z:X,((∑'i,ρ i z^2)^(1/2:ℝ))^2 ∂ν)≤_
  simp only [he]
  rw [lintegral_tsum fun i=>((hρ i).1.pow_const 2).aemeasurable]
  calc
    _≤∑'i,(width ν (Γ i)+δ i):=tsum_le_tsum fun i=>(hρa i).le
    _=_:=tsum_add
    _≤_:=by gcongr

/-- Finite families are an exact specialization with no cardinality
penalty beyond the sum of their genuine width bounds. -/
theorem actual_width_finite_iUnion_le {ι:Type*}[Fintype ι](ν:Measure X)(Γ:ι→Set (Curve J X)):
    width ν (⋃i,Γ i)≤∑i,width ν (Γ i):=by
  simpa only [tsum_fintype] using actual_width_iUnion_le ν Γ

end GeneralMultibrot.ParametricWidth
