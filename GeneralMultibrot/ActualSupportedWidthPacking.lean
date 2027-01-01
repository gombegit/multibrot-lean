/- Direct metric series and parallel bounds for actual selected path
subfamilies with genuine measurable disjoint physical supports.
No full auxiliary little-rectangle uniformization or implicit extremal
metric optimizer is assumed. Infinite infima are handled exactly. -/
module
public import GeneralMultibrot.ParametricWidth
public import GeneralMultibrot.ActualMeasuredVerticalWidth

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal BigOperators Classical
open GeneralMultibrot.ParametricWidth GeneralMultibrot.ActualMeasuredVerticalWidth
namespace GeneralMultibrot.ActualSupportedWidthPacking
set_option maxHeartbeats 8000000

/-- Unit-interval actual physical metric overflow comparison; one
subpath for each member may depend on the test metric, so this is
strong enough for actual affine path restrictions. -/
theorem actual_width_mono_overflow (Γ Δ:Set (Curve Ipar ℂ))
    (h:∀g∈Γ,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Δ,length δ ρ≤length g ρ):
    width volume Γ≤width volume Δ:=by
  unfold width
  refine le_iInf fun ρ=>?_
  apply width_le_area
  refine ⟨ρ.2.1,?_⟩
  intro g hg
  obtain ⟨δ,hδ,hle⟩:=h g hg ρ.1 ρ.2.1
  exact (ρ.2.2 δ hδ).trans hle

/-- Supported metric restriction preserves a true physical curve's
whole arclength exactly. -/
theorem length_on_actual_support {γ:Curve Ipar ℂ} {S:Set ℂ} (hg:∀t,γ.path t∈S) (ρ:ℂ→ℝ≥0∞):
    length γ (S.indicator ρ)=length γ ρ:=by
  apply lintegral_congr
  intro t;exact indicator_of_mem (hg t) _

/-- For actual disjoint measurable supports, the sum of family widths
is no larger than their union width (parallel packing). -/
theorem actual_disjoint_supported_parallel {ι:Type} [Fintype ι]
    (Γ:ι→Set (Curve Ipar ℂ)) (S:ι→Set ℂ)
    (hSm:∀i,MeasurableSet (S i)) (hD:Pairwise (fun i j=>Disjoint (S i) (S j)))
    (hS:∀i,∀γ∈Γ i,∀t,γ.path t∈S i):
    ∑i:ι,width volume (Γ i)≤width volume (⋃i,Γ i):=by
  classical
  unfold width
  refine le_iInf fun ρ=>?_
  have hEach(i:ι):width volume (Γ i)≤∫⁻z in S i,(ρ.1 z)^2:=by
    have hAd:admissible (Γ i) ((S i).indicator ρ.1):=by
      refine ⟨ρ.2.1.indicator (hSm i),?_⟩
      intro γ hγ
      rw [length_on_actual_support (hS i γ hγ)]
      exact ρ.2.2 γ (mem_iUnion.2 ⟨i,hγ⟩)
    have he:(fun z=>((S i).indicator ρ.1 z)^2)=(S i).indicator (fun z=>(ρ.1 z)^2):=by
      funext z;by_cases hz:z∈S i <;> simp [hz]
    exact (width_le_area hAd).trans_eq (by rw [he,lintegral_indicator (hSm i)])
  -- The left-hand width notation is definitionally the same iInf.
  change (∑i:ι,width volume (Γ i))≤∫⁻z,(ρ.1 z)^2
  calc
    _≤∑i:ι,∫⁻z in S i,(ρ.1 z)^2:=Finset.sum_le_sum fun i _=>hEach i
    _=∫⁻z in ⋃i∈(Finset.univ:Finset ι),S i,(ρ.1 z)^2:=
      (lintegral_biUnion_finset (fun i _ j _ hne=>hD hne) (fun i _=>hSm i) _).symm
    _≤_:=lintegral_mono' Measure.restrict_le_self le_rfl

/-- Simultaneous true disjoint support guarantees that the square of
the sum of supported densities has no cross terms. -/
theorem disjoint_supported_sum_sq {ι:Type} [Fintype ι] (S:ι→Set ℂ)
    (hD:Pairwise (fun i j=>Disjoint (S i) (S j))) (f:ι→ℂ→ℝ≥0∞) (z:ℂ):
    (∑i:ι,(S i).indicator (f i) z)^2=∑i:ι,((S i).indicator (f i) z)^2:=by
  classical
  by_cases h:∃i,z∈S i
  · obtain ⟨i,hi⟩:=h
    have hz(j:ι)(hne:j≠i):z∉S j:=fun hJ=>disjoint_left.1 (hD hne) hJ hi
    have he:(∑j:ι,(S j).indicator (f j) z)=(S i).indicator (f i) z:=
      Finset.sum_eq_single i (fun j _ hne=>indicator_of_notMem (hz j hne) _) (fun h=>False.elim (h (Finset.mem_univ i)))
    have he':(∑j:ι,((S j).indicator (f j) z)^2)=((S i).indicator (f i) z)^2:=
      Finset.sum_eq_single i (fun j _ hne=>by rw [indicator_of_notMem (hz j hne),zero_pow (by decide:2≠0)]) (fun h=>False.elim (h (Finset.mem_univ i)))
    rw [he,he']
  · push Not at h
    simp [indicator_of_notMem (h _)]

/-- Exact weighted series upper bound: every full actual path
contains (in metric length) one member of each supported terminal
family. The support disjointness is genuine and measurable. The
infimum over all admissible family metrics is not replaced by a
chosen upper estimate. -/
theorem actual_disjoint_supported_series_weighted {ι:Type} [Fintype ι]
    (G:Set (Curve Ipar ℂ)) (Γ:ι→Set (Curve Ipar ℂ)) (S:ι→Set ℂ)
    (hSm:∀i,MeasurableSet (S i)) (hD:Pairwise (fun i j=>Disjoint (S i) (S j)))
    (hS:∀i,∀γ∈Γ i,∀t,γ.path t∈S i)
    (hOver:∀i,∀g∈G,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Γ i,length δ ρ≤length g ρ)
    (hFinite:∀i,width volume (Γ i)≠∞) (weight:ι→ℝ≥0∞) (hweight:∑i:ι,weight i=1):
    width volume G≤∑i:ι,(weight i)^2*width volume (Γ i):=by
  classical
  let R(i:ι):Type:={ρ:ℂ→ℝ≥0∞ // admissible (Γ i) ρ}
  have hNon(i:ι):Nonempty (R i):=by
    by_contra h
    haveI:IsEmpty (R i):=not_nonempty_iff.mp h
    have he:width volume (Γ i)=∞:=by unfold width;change (⨅r:R i,∫⁻z,(r.1 z)^2)=∞;simp
    exact hFinite i he
  let ρ0:∀i,R i:=fun i=>Classical.choice (hNon i)
  let M(r:∀i,R i)(i:ι):ℝ≥0∞:=weight i^2*(∫⁻z:ℂ,(r i).1 z^2)
  have hweightFin(i:ι):weight i≠∞:=ne_top_of_le_ne_top (by norm_num: (1:ℝ≥0∞)≠∞)
    (hweight ▸ Finset.single_le_sum (fun j _=>show 0≤weight j from bot_le) (Finset.mem_univ i))
  have hAll(r:∀i,R i):width volume G≤∑i:ι,M r i:=by
    let f(i:ι)(z:ℂ):ℝ≥0∞:=(S i).indicator (fun z=>weight i*(r i).1 z) z
    let σ(z:ℂ):ℝ≥0∞:=∑i:ι,f i z
    have hf(i:ι):Measurable (f i):=((r i).2.1.const_mul _).indicator (hSm i)
    have hσ:Measurable σ:=Finset.measurable_sum _ (fun i _=>hf i)
    have hAd:admissible G σ:=by
      refine ⟨hσ,?_⟩
      intro g hg
      have hEach(i:ι):weight i≤length g (f i):=by
        obtain ⟨δ,hδ,hLe⟩:=hOver i g hg (f i) (hf i)
        have hLen:length δ (f i)=weight i*length δ (r i).1:=by
          change length δ ((S i).indicator (fun z=>weight i*(r i).1 z))=_
          rw [length_on_actual_support (hS i δ hδ)]
          exact lintegral_const_mul _ ((r i).2.1.comp δ.path.continuous.measurable)
        calc
          weight i=weight i*1:=(mul_one _).symm
          _≤weight i*length δ (r i).1:=by gcongr;exact (r i).2.2 δ hδ
          _=length δ (f i):=hLen.symm
          _≤length g (f i):=hLe
      rw [←hweight]
      have he:length g σ=∑i:ι,length g (f i):=by
        unfold length
        change (∫⁻t,∑i:ι,f i (g.path t) ∂g.len)=_
        exact lintegral_finsetSum' _ (fun i _=>((hf i).comp g.path.continuous.measurable).aemeasurable)
      rw [he];exact Finset.sum_le_sum fun i _=>hEach i
    refine (width_le_area hAd).trans ?_
    have hSq(z:ℂ):(σ z)^2=∑i:ι,(f i z)^2:=disjoint_supported_sum_sq S hD (fun i z=>weight i*(r i).1 z) z
    simp_rw [hSq]
    rw [lintegral_finsetSum' _ (fun i _=>((hf i).pow_const 2).aemeasurable)]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _≤∫⁻z:ℂ,(weight i*(r i).1 z)^2:=lintegral_mono fun z=>pow_le_pow_left' (show f i z≤weight i*(r i).1 z from by unfold f;by_cases hz:z∈S i <;> simp [hz]) 2
      _=M r i:=by unfold M;simp only [mul_pow];rw [lintegral_const_mul _ ((r i).2.1.pow_const 2)]
  have hInf:width volume G≤⨅r:∀i,R i,∑i:ι,M r i:=le_iInf hAll
  letI:Nonempty (∀i,R i):=⟨ρ0⟩
  have hDir(t:Finset ι)(r s:∀i,R i):∃u,∀i∈t,M u i≤M r i∧M u i≤M s i:=by
    let u:∀i,R i:=fun i=>if M r i≤M s i then r i else s i
    refine ⟨u,fun i _=>?_⟩
    by_cases h:M r i≤M s i
    · exact ⟨by simp [M,u,h],by simpa [M,u,h] using h⟩
    · exact ⟨by simpa [M,u,h] using (le_of_not_ge h),by simp [M,u,h]⟩
  rw [ENNReal.iInf_sum hDir] at hInf
  refine hInf.trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have hEval:(⨅r:∀i,R i,M r i)=(weight i)^2*width volume (Γ i):=by
    haveI:Nonempty (R i):=hNon i
    rw [show width volume (Γ i)=⨅r:R i,∫⁻z:ℂ,r.1 z^2 from rfl,ENNReal.mul_iInf (fun h=>False.elim (ENNReal.pow_ne_top (hweightFin i) h))]
    apply le_antisymm
    · refine le_iInf fun q=>?_
      let r:=Function.update ρ0 i q
      have he:r i=q:=Function.update_self _ _ _
      exact (iInf_le (fun r=>M r i) r).trans_eq (by unfold M;rw [he])
    · refine le_iInf fun r=>?_
      exact iInf_le (fun q:R i=>weight i^2*∫⁻z:ℂ,q.1 z^2) (r i)
  exact hEval.le


/-- The exact harmonic series bound for actual paths through a finite
family of genuinely disjoint measured terminal supports. Every
positive finite terminal width is used with its exact optimal weight. -/
theorem actual_disjoint_supported_series_harmonic {ι:Type} [Fintype ι] [Nonempty ι]
    (G:Set (Curve Ipar ℂ)) (Γ:ι→Set (Curve Ipar ℂ)) (S:ι→Set ℂ)
    (hSm:∀i,MeasurableSet (S i)) (hD:Pairwise (fun i j=>Disjoint (S i) (S j)))
    (hS:∀i,∀γ∈Γ i,∀t,γ.path t∈S i)
    (hOver:∀i,∀g∈G,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Γ i,length δ ρ≤length g ρ)
    (hFinite:∀i,width volume (Γ i)≠∞) (hPos:∀i,0<(width volume (Γ i)).toReal):
    (width volume G).toReal≤(∑i:ι,((width volume (Γ i)).toReal)⁻¹)⁻¹:=by
  classical
  let b(i:ι):ℝ:=(width volume (Γ i)).toReal
  let B:ℝ:=∑i:ι,(b i)⁻¹
  have hB:0<B:=Finset.sum_pos (fun i _=>inv_pos.mpr (hPos i)) Finset.univ_nonempty
  let u:=B⁻¹
  have hu:0<u:=inv_pos.mpr hB
  let weight(i:ι):ℝ≥0∞:=ENNReal.ofReal (u/b i)
  have hSum:∑i:ι,u/b i=1:=by
    simp_rw [div_eq_mul_inv,←Finset.mul_sum]
    exact inv_mul_cancel₀ hB.ne'
  have hweight:∑i:ι,weight i=1:=by
    rw [show (∑i:ι,weight i)=ENNReal.ofReal (∑i:ι,u/b i) from
      (ENNReal.ofReal_sum_of_nonneg (fun i _=>div_nonneg hu.le (hPos i).le)).symm,hSum,ENNReal.ofReal_one]
  have H:=actual_disjoint_supported_series_weighted G Γ S hSm hD hS hOver hFinite weight hweight
  have hFin:(∑i:ι,(weight i)^2*width volume (Γ i))≠∞:=
    ENNReal.sum_ne_top.2 (fun i _=>ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hFinite i))
  have hR:=ENNReal.toReal_mono hFin H
  rw [ENNReal.toReal_sum (fun i _=>ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hFinite i))] at hR
  have hEach(i:ι):((weight i)^2*width volume (Γ i)).toReal=u^2*(b i)⁻¹:=by
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,show (weight i).toReal=u/b i from ENNReal.toReal_ofReal (div_nonneg hu.le (hPos i).le)]
    change (u/b i)^2*b i=u^2*(b i)⁻¹
    field_simp [(hPos i).ne']
  have hR':(width volume G).toReal≤∑i:ι,u^2*(b i)⁻¹:=hR.trans_eq (Finset.sum_congr rfl (fun i _=>hEach i))
  rw [←Finset.mul_sum] at hR'
  change (width volume G).toReal≤u^2*B at hR'
  have he:u^2*B=u:=by dsimp [u];field_simp [hB.ne']
  rw [he] at hR'
  exact hR'

end GeneralMultibrot.ActualSupportedWidthPacking
