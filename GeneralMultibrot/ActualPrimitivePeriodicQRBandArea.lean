/- Exact local-degree end test in real physical coordinates for the
corrected return. The only distortion is normalized area; the
geometric path and its true derivative are untouched. The full
period includes the seam exactly, and the original gap support
costs e times its one-turn energy. -/
module
public import GeneralMultibrot.ActualPrimitivePeriodicQRMetric
public import GeneralMultibrot.PrimitiveActualEndMetric
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePeriodicQRMetric
open GeneralMultibrot.PrimitiveActualEndMetric
namespace GeneralMultibrot.ActualPrimitivePeriodicQRBandArea
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option Elab.async false

theorem actual_periodic_fundamental_measure {a:ℝ}(ha:0<a){H:Set ℝ}(hH:MeasurableSet H)
    (hPer:∀x:ℝ,∀n:ℤ,x+a*(n:ℝ)∈H↔x∈H)(e:ℕ):
    volume (Ico 0 ((e:ℝ)*a)∩H)=(e:ℝ≥0∞)*volume (Ico 0 a∩H):=by
  induction e with
  |zero=>simp
  |succ m ih=>
    let b:ℝ:=(m:ℝ)*a
    let A:=Ico 0 b∩H
    let B:=Ico b (b+a)∩H
    have hb:0≤b:=by dsimp [b];positivity
    have hba:b≤b+a:=le_add_of_nonneg_right ha.le
    have he:Ico 0 (((m+1:ℕ):ℝ)*a)∩H=A∪B:=by
      ext x
      push_cast
      rw [add_mul,one_mul]
      change (0≤x∧x<b+a)∧x∈H↔((0≤x∧x<b)∧x∈H)∨((b≤x∧x<b+a)∧x∈H)
      constructor
      · rintro ⟨⟨h0,h1⟩,h2⟩
        by_cases hx:x<b
        · exact Or.inl ⟨⟨h0,hx⟩,h2⟩
        · exact Or.inr ⟨⟨not_lt.1 hx,h1⟩,h2⟩
      · rintro (⟨⟨h0,h1⟩,h2⟩|⟨⟨h0,h1⟩,h2⟩)
        · exact ⟨⟨h0,h1.trans_le hba⟩,h2⟩
        · exact ⟨⟨hb.trans h0,h1⟩,h2⟩
    have hDis:Disjoint A B:=disjoint_left.2 (fun x hx hx'=>not_le_of_gt hx.1.2 hx'.1.1)
    have hBm:MeasurableSet B:=measurableSet_Ico.inter hH
    have hBpre:B=(fun x:ℝ=>x-b) ⁻¹' (Ico 0 a∩H):=by
      ext x
      change ((b≤x∧x<b+a)∧x∈H)↔((0≤x-b∧x-b<a)∧x-b∈H)
      have hMem:x∈H↔x-b∈H:=by
        have hh:=hPer (x-b) (m:ℤ)
        have he:x-b+a*((m:ℤ):ℝ)=x:=by dsimp [b];push_cast;ring
        rwa [he] at hh
      rw [hMem]
      constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h3⟩
    have hVol:volume B=volume (Ico 0 a∩H):=by
      rw [hBpre,←Measure.map_apply (by fun_prop : Measurable (fun x:ℝ=>x-b)) (measurableSet_Ico.inter hH),
        show Measure.map (fun x:ℝ=>x-b) volume=volume by simpa [sub_eq_add_neg] using map_add_right_eq_self volume (-b)]
    rw [he,measure_union hDis hBm,hVol]
    change volume (Ico 0 ((m:ℝ)*a)∩H)+volume (Ico 0 a∩H)=(↑(m+1):ℝ≥0∞)*volume (Ico 0 a∩H)
    rw [ih,Nat.cast_succ,add_mul,one_mul]

theorem actual_reflected_fundamental_area {a:ℝ}(ha:0<a){H:Set ℝ}(hH:MeasurableSet H)
    (hPer:∀x:ℝ,∀n:ℤ,x+a*(n:ℝ)∈H↔x∈H)(e:ℕ):
    volume (Ico 0 ((e:ℝ)*a) ∩ (fun x:ℝ=>-x)⁻¹'H)=(e:ℝ≥0∞)*volume (Ico 0 a∩H):=by
  let m:ℝ:=(e:ℝ)*a
  have hSet:Ico (0:ℝ) m ∩ (fun x:ℝ=>-x)⁻¹'H=(fun x:ℝ=>(-1:ℝ)*x)⁻¹'(Ioc (-m) 0∩H):=by
    ext x
    simp only[mem_inter_iff,mem_Ico,mem_preimage,neg_mul,one_mul,mem_Ioc]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h₃⟩
  have hTrans:Ioc (-m) 0∩H=(fun x:ℝ=>x+m)⁻¹'(Ioc 0 m∩H):=by
    ext x
    have hP:x+m∈H↔x∈H:=by
      simpa[m,mul_comm] using hPer x (e:ℤ)
    simp only[mem_inter_iff,mem_Ioc,mem_preimage,hP]
    constructor <;>rintro ⟨⟨h₁,h₂⟩,h₃⟩<;>exact ⟨⟨by linarith,by linarith⟩,h₃⟩
  change volume (Ico (0:ℝ) m∩(fun x:ℝ=>-x)⁻¹'H)=_
  rw[hSet,Real.volume_preimage_mul_left (by norm_num:(-1:ℝ)≠0)]
  norm_num
  rw[hTrans,←Measure.map_apply (by fun_prop:Measurable (fun x:ℝ=>x+m)) (measurableSet_Ioc.inter hH)]
  rw[map_add_right_eq_self volume m]
  have hAe:Ico (0:ℝ) m=ᵐ[(volume:Measure ℝ)]Ioc 0 m:=Ico_ae_eq_Ioc
  have hA:(Ico (0:ℝ) m∩H)=ᵐ[volume](Ioc 0 m∩H):=by
    filter_upwards[hAe] with z hz
    exact and_congr_left (fun _=>hz)
  rw[←measure_congr hA]
  exact actual_periodic_fundamental_measure ha hH hPer e

theorem actual_normalized_fundamental_density {a l:ℝ}(ha:0<a)(hl:0≤l)
    {H:Set ℝ}(hH:MeasurableSet H)(hPer:∀x:ℝ,∀n:ℤ,x+a*(n:ℝ)∈H↔x∈H)(e:ℕ):
    let r:ℂ→ℝ≥0∞:=(Complex.re ⁻¹' ((fun x:ℝ=>-x)⁻¹'H)).indicator (fun _=>ENNReal.ofReal l)
    ∫⁻ z in fundamental 1 ((e:ℝ)*a),r z^2=
      ENNReal.ofReal (l^2)*(e:ℝ≥0∞)*volume (Ico 0 a∩H):=by
  let D: Set ℂ := Complex.re ⁻¹' ((fun x:ℝ=>-x)⁻¹'H)
  let r:ℂ→ℝ≥0∞:=D.indicator (fun _=>ENNReal.ofReal l)
  let m:ℝ:=(e:ℝ)*a
  let B:=fundamental 1 m
  have hDm:MeasurableSet D:=(hH.preimage continuous_id.neg.measurable).preimage continuous_re.measurable
  have hBm:MeasurableSet B:=(isOpen_S 1).measurableSet.inter ((measurableSet_Ici.preimage continuous_re.measurable).inter (measurableSet_Iio.preimage continuous_re.measurable))
  have he:(fun z:ℂ=>r z^2)=D.indicator (fun _=>ENNReal.ofReal (l^2)):=by
    funext z;by_cases hz:z∈D<;>simp[r,hz,ENNReal.ofReal_pow hl]
  change ∫⁻z in B,r z^2=_
  rw[he,lintegral_indicator hDm,lintegral_const,Measure.restrict_restrict hDm,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hSet:D∩B=Complex.measurableEquivRealProd ⁻¹' ((Ico 0 m∩(fun x:ℝ=>-x)⁻¹'H)×ˢIoo (0:ℝ) 1):=by
    ext z;simp[D,B,fundamental,S,mem_Ico,mem_Ioo,mem_preimage,mem_prod];tauto
  have hM:MeasurableSet ((Ico 0 m∩(fun x:ℝ=>-x)⁻¹'H)×ˢIoo (0:ℝ) 1):=
    (measurableSet_Ico.inter (hH.preimage (continuous_id.neg.measurable))).prod measurableSet_Ioo
  rw[hSet,Complex.volume_preserving_equiv_real_prod.measure_preimage hM.nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]
  rw[actual_reflected_fundamental_area ha hH hPer e]
  ac_rfl


end GeneralMultibrot.ActualPrimitivePeriodicQRBandArea
