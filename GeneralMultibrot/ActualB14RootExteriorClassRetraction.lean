/-  The actual root exterior is a deformation retract of the
plane minus the root chart center for paths already lying
outside the root disk. No assertion about local connectivity
of the actual Julia set is used. -/
module
public import GeneralMultibrot.ActualB13PhysicalRadialPush
public import GeneralMultibrot.ActualB14PieceQcCommonOuterArmClass
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 2900000

theorem actual_root_chart_retract (χ:ℂ≃ₜℂ):
    ContinuousOn (chartPush χ) ({χ.symm 0}:Set ℂ)ᶜ∧
    MapsTo (chartPush χ) ({χ.symm 0}:Set ℂ)ᶜ {z:ℂ|1≤‖χ z‖}∧
    EqOn (chartPush χ) id {z:ℂ|1≤‖χ z‖}:=by
  have hne:∀z∈({χ.symm 0}:Set ℂ)ᶜ,‖χ z‖≠0:=by
    intro z hz hn
    exact hz (χ.injective ((norm_eq_zero.1 hn).trans (χ.apply_symm_apply 0).symm))
  refine ⟨?_,?_,?_⟩
  · unfold chartPush
    apply χ.symm.continuous.comp_continuousOn
    exact (continuous_ofReal.comp_continuousOn (continuousOn_const.sup (χ.continuous.continuousOn.norm.inv₀ hne))).mul χ.continuous.continuousOn
  · intro z hz
    change 1≤‖χ (chartPush χ z)‖
    simp only[chartPush,χ.apply_symm_apply,norm_mul,norm_real,Real.norm_of_nonneg (zero_le_one.trans (le_max_left 1 _))]
    calc 1=‖χ z‖⁻¹*‖χ z‖:=by rw[inv_mul_cancel₀ (hne z hz)]
      _≤max 1 ‖χ z‖⁻¹*‖χ z‖:=mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · intro z hz
    change 1≤‖χ z‖ at hz
    simp only[chartPush,id_eq,max_eq_left (inv_le_one_of_one_le₀ hz),ofReal_one,one_mul,χ.symm_apply_apply]

/-- Project a whole path-class square from the actual center
complement to the root exterior. The same fixed endpoints and
both already exterior boundary paths remain literal. -/
theorem actual_root_retract_class (χ:ℂ≃ₜℂ){g h:ℝ→ℂ}
    (G:FullPath {z:ℂ|1≤‖χ z‖} (g 0) (g 1) g)(H:FullPath {z:ℂ|1≤‖χ z‖} (h 0) (h 1) h)
    (C:Lnd ({χ.symm 0}:Set ℂ)ᶜ g h):Lnd {z:ℂ|1≤‖χ z‖} g h:=by
  have hRet:=actual_root_chart_retract χ
  have hEnd:g 1∈({χ.symm 0}:Set ℂ)ᶜ:=by
    intro he
    have hh:=G.2.1 oI
    change 1≤‖χ (g 1)‖ at hh
    rw[mem_singleton_iff.1 he,χ.apply_symm_apply,norm_zero] at hh
    linarith
  obtain ⟨K,hK,hKm,hKe,hKf⟩:=C.full_square hEnd
  refine ⟨chartPush χ∘K,hRet.1.comp hK hKm,(hRet.2.1.comp hKm).mono_left (prod_mono_right landed_sub),?_,?_⟩
  · intro t ht
    constructor
    · change chartPush χ (K (0,t))=g t
      rw[(hKe t ht).1];exact hRet.2.2 (G.2.1 ht)
    · change chartPush χ (K (1,t))=h t
      rw[(hKe t ht).2];exact hRet.2.2 (H.2.1 ht)
  · intro t ht
    constructor
    · change chartPush χ (K (t,0))=g 0
      rw[(hKf t ht).1];exact hRet.2.2 (G.2.1 zI)
    · change chartPush χ (K (t,1))=g 1
      rw[(hKf t ht).2];exact hRet.2.2 (G.2.1 oI)

/-- The registered loop differences plus one calibrated base
access give every root access class in the actual exterior. -/
theorem actual_root_family_from_base_and_w {O V:Set ℂ}{F:ℂ→ℂ}(hF:Continuous F)(hMap:MapsTo F O V)
    {p q x p' q' x':ℂ}{r s r' s':ℝ→ℂ}
    (R:FullPath O p x r)(S:FullPath O q x s)(R':FullPath V p' x' r')(S':FullPath V q' x' s')
    (hBase:Lnd V (F∘r) r')
    (hW:Lnd V (F∘join r (reversePath s)) (join r' (reversePath s'))):Lnd V (F∘s) s':=by
  have FR:=R.compOn hF.continuousOn hMap
  have FS:=S.reverse.compOn hF.continuousOn hMap
  have hp:F p=p':=FR.2.2.1.symm.trans (hBase.ends.1.trans R'.2.2.1)
  have hx:F x=x':=FR.2.2.2.symm.trans (hBase.ends.2.trans R'.2.2.2)
  have hq:F q=q':=by simpa only[Function.comp_apply,join_one,reversePath,sub_self,S.2.2.1,S'.2.2.1] using hW.ends.2
  rw[hp,hx] at FR
  rw[hx,hq] at FS
  have hW':Lnd V (join (F∘r) (F∘reversePath s)) (join r' (reversePath s')):=by simpa only[comp_join_eq] using hW
  have ht:=actual_PieceQc_extract_landed_tail_from_registered_arm FR R' FS.asLanded S'.reverse.asLanded hBase hW'
  have he:=ht.reverse (hMap (S.reverse.2.1 oI))
  -- both double reversals are literally the original paths
  rw [show reversePath (F ∘ reversePath s)=F ∘ s by funext t;simp[reversePath],
      show reversePath (reversePath s')=s' by funext t;simp[reversePath]] at he
  exact he

end GeneralMultibrot.ActualB14PieceQc
