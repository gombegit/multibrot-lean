/- Actual common start of the two log correction paths for every d.
The limit at q=0 is not postulated: the negative residue is O_d,k(q). -/
module
public import GeneralMultibrot.ActualRootArmSafeMix
public import GeneralMultibrot.SatelliteStageCMarkControls
public import GeneralMultibrot.SatelliteMovingJointChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
open GeneralMultibrot.SatelliteNegativeMarkQuantitative GeneralMultibrot.SatelliteFinalMarkQuantitative
open GeneralMultibrot.SatelliteStageCMarkControls
open GeneralMultibrot.SatelliteActualParentReturn GeneralMultibrot.SatelliteMovingJointChart
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2400000
def rootW (d:ℕ) (q:ℝ) : ℂ := (baseCoord d (radius q):ℂ)
def parentRootW (d k:ℕ)(ξ:ℂ)(q:ℝ): ℂ := if q≤0 then rootW d 0 else chi q (marks d ξ q k)

lemma radius_closed_range {q:ℝ}(hq:0≤q)(hq3:q≤1/3) : radius q∈Icc (1/2:ℝ) 1:=by
  unfold radius
  constructor
  · apply (le_div_iff₀ (by linarith)).2;linarith
  · apply (div_le_iff₀ (by linarith)).2;linarith

lemma rootW_cont (d:ℕ) : ContinuousOn (rootW d) (Icc 0 (1/3)):=by
  have hr:ContinuousOn radius (Icc 0 (1/3)):=by
    exact (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id) (fun q hq=>by linarith [hq.1])
  have hnum:Continuous (fun t:ℝ=>t*(∑ j∈range (d-1),t^j)):=by fun_prop
  have hden:Continuous (fun t:ℝ=>(∑ j∈range (d+1),t^j)):=by fun_prop
  have hc:ContinuousOn (baseCoord d) (Icc (1/2) 1):=hnum.continuousOn.div hden.continuousOn fun t ht=>by
    have h:=geom_real_bounds (by linarith [ht.1]:0≤t) ht.2 (show 0<d+1 by omega)
    exact (show 0<(∑ j∈range (d+1),t^j) by linarith [h.1]).ne'
  exact continuous_ofReal.comp_continuousOn (hc.comp hr fun q hq=>radius_closed_range hq.1 hq.2)

lemma rootW_eq_actual_positive {d:ℕ}(hd:2≤d){q:ℝ}(hq:0<q)(hq3:q≤1/3) :
    rootW d q=chi q (marks d 1 q 1):=by
  have h:=radius_in q hq (by linarith)
  rw [rootW,first_mark (by omega) hq (by linarith),one_mul]
  change (baseCoord d (radius q):ℂ)=stageChi q ((radius q:ℂ)^d)
  rw [stageChi_eq_coord hq,coord,baseCoord_cast hd h.1.le h.2]

lemma rootW_initial (d:ℕ):rootW d 0=((((d-1:ℕ):ℝ)/((d+1:ℕ):ℝ):ℝ):ℂ):=by
  simp [rootW,baseCoord,radius]

lemma rootW_bounds {d:ℕ}(hd:2≤d){q:ℝ}(hq:0≤q)(hq3:q≤1/3) :
    δd d≤(rootW d q).re ∧ ‖rootW d q‖≤1-δd d:=by
  have hD:0<(d:ℝ)+1:=by positivity
  rcases hq.eq_or_lt with hq0|hq0
  · have he:q=0:=hq0.symm
    subst q; rw [rootW_initial,ofReal_re,norm_real,Real.norm_of_nonneg (by positivity)]
    push_cast [Nat.cast_sub (show 1≤d by omega)]
    unfold δd
    constructor
    · rw [div_le_div_iff₀ (by positivity) hD]; nlinarith [show 2≤(d:ℝ) by exact_mod_cast hd]
    · rw [div_le_iff₀ hD]
      have h:(1/(4*((d:ℝ)+1)))*((d:ℝ)+1)=1/4:=by field_simp
      rw [sub_mul,one_mul,h];linarith
  · have hr:=radius_closed_range hq0.le hq3
    have ht:=radius_in q hq0 (by linarith)
    obtain ⟨hl,hu⟩:=baseCoord_bounds hd hr.1 ht.2
    rw [rootW,ofReal_re,norm_real,Real.norm_of_nonneg (show 0≤baseCoord d (radius q) by linarith [show 0<1/(2*((d:ℝ)+1)) by positivity])]
    unfold δd
    have h1:1/(4*((d:ℝ)+1))≤1/(2*((d:ℝ)+1)):=one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2:1/(4*((d:ℝ)+1))≤1/((d:ℝ)+1):=one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨h1.trans hl,by linarith⟩

lemma actual_marks_cont {d:ℕ}(hd:0<d){ξ:ℂ}(hξ:‖ξ‖=1)(j:ℕ) :
    ContinuousOn (fun q=>marks d ξ q j) (Ioo 0 1) ∧ ∀ q∈Ioo (0:ℝ) 1,‖marks d ξ q j‖<1:=by
  have hr:ContinuousOn radius (Ioo 0 1):=by
    exact (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id) (fun q hq=>by linarith [hq.1])
  induction j with
  | zero =>
    refine ⟨continuous_ofReal.comp_continuousOn hr,?_⟩
    intro q hq
    simp only [marks,Function.iterate_zero,Function.id_def,norm_real]
    have h:=radius_in q hq.1 hq.2
    rw [Real.norm_of_nonneg h.1.le];exact h.2
  | succ j ih =>
    have hEq(q:ℝ):marks d ξ q (j+1)=diskPhase d ξ (radius q) (marks d ξ q j):=by rw [marks,Function.iterate_succ_apply'];rfl
    constructor
    · intro q hq
      have ht:=radius_in q hq.1 hq.2
      have hz:marks d ξ q j∈ball 0 1:=mem_ball_zero_iff.2 (ih.2 q hq)
      have hh:=diskPhase_joint_cont hd ξ ht.1.le ht.2 hz
      have hcc : ContinuousWithinAt (fun q=>diskPhase d ξ (radius q) (marks d ξ q j)) (Ioo 0 1) q :=
        ContinuousAt.comp_continuousWithinAt (g:=fun p : ℝ × ℂ =>diskPhase d ξ p.1 p.2) (f:=fun q:ℝ=>(radius q,marks d ξ q j)) hh ((hr q hq).prodMk (ih.1 q hq))
      exact hcc.congr (fun q _=>hEq q) (hEq q)
    · intro q hq
      have ht:=radius_in q hq.1 hq.2
      rw [hEq]
      exact mem_ball_zero_iff.1 (diskPhase_maps hd hξ ht.1.le ht.2 (mem_ball_zero_iff.2 (ih.2 q hq)))

lemma parentRootW_error {d k:ℕ}(hd:2≤d)(hk:2≤k){ξ:ℂ}(hξ:IsPrimitiveRoot ξ k)
    {q:ℝ}(hq:0<q)(hq3:q≤1/3)(hs:q*(d:ℝ)^3*(k:ℝ)^2≤1/10000):
    ‖parentRootW d k ξ q-rootW d q‖≤16*(d:ℝ)^2*(k:ℝ)^2*q:=by
  have ht:=radius_in q hq (by linarith)
  have hM:‖marks d ξ q k‖≤1:=(actual_marks_cont (by omega) (hξ.norm'_eq_one (by omega)) k).2 q ⟨hq,by linarith⟩ |>.le
  have htD:‖(radius q:ℂ)^d‖≤1:=by rw [norm_pow,norm_real,Real.norm_of_nonneg ht.1.le];exact pow_le_one₀ ht.1.le ht.2.le
  obtain ⟨hErr,-,-,-⟩:=orbit_marks_control hd hk hξ hq hs
  have h1:=hErr k (by omega) le_rfl
  rw [hξ.pow_eq_one,one_mul] at h1
  have h2:=chi_sub hq (by linarith) hM htD
  rw [parentRootW,if_neg (not_le.2 hq),rootW_eq_actual_positive hd hq hq3,first_mark (by omega) hq (by linarith),one_mul]
  refine h2.trans ?_
  apply (div_le_iff₀ hq).2
  calc
    ‖marks d ξ q k-(radius q:ℂ)^d‖≤16*(d:ℝ)^2*(k:ℝ)*((k:ℝ)-1)*q^2:=h1
    _≤16*(d:ℝ)^2*(k:ℝ)^2*q*q:=by
      nlinarith [mul_nonneg (show 0≤16*(d:ℝ)^2*(k:ℝ) by positivity) (sq_nonneg q)]

theorem parentRootW_controls {d k:ℕ}(hd:2≤d)(hk:2≤k){ξ:ℂ}(hξ:IsPrimitiveRoot ξ k)
    {q₁:ℝ}(hq₁:0<q₁)(hq₁3:q₁≤1/3)(hs:q₁*(d:ℝ)^3*(k:ℝ)^2≤1/10000) :
    ContinuousOn (parentRootW d k ξ) (Icc 0 q₁) ∧
    parentRootW d k ξ 0=rootW d 0 ∧
    (∀ q∈Icc (0:ℝ) q₁,δd d≤(parentRootW d k ξ q).re ∧ ‖parentRootW d k ξ q‖≤1-δd d) ∧
    (∀ q∈Ioc (0:ℝ) q₁,∀ j<k,chi q (marks d ξ q j)=0 ∨
      (‖chi q (marks d ξ q j)-1‖≤2*(k:ℝ)*q ∧ ‖chi q (marks d ξ q j)-1‖≤δd d/8)):=by
  have hsmall {q:ℝ}(hq:q∈Ioc 0 q₁):q*(d:ℝ)^3*(k:ℝ)^2≤1/10000:=by
    calc _≤q₁*(d:ℝ)^3*(k:ℝ)^2:=by gcongr;exact hq.2
      _≤_:=hs
  have hEq (q:ℝ)(hq:q∈Ioc 0 q₁):parentRootW d k ξ q=chi q (marks d ξ q k):=if_neg (not_le.2 hq.1)
  have h0:parentRootW d k ξ 0=rootW d 0:=by simp [parentRootW]
  refine ⟨?_,h0,?_,?_⟩
  · have hc:ContinuousOn (fun q=>chi q (marks d ξ q k)) (Ioc 0 q₁):=by
      have hm:=actual_marks_cont (by omega:d>0) (hξ.norm'_eq_one (by omega)) k
      have hsub:Ioc (0:ℝ) q₁⊆Ioo 0 1:=fun q hq=>⟨hq.1,by linarith [hq.2]⟩
      exact chi_contOn continuousOn_id (hm.1.mono hsub) (fun q hq=>hq.1) (fun q hq=>by linarith [hq.2])
        (fun q hq=>(hm.2 q (hsub hq)).le)
    intro q hq
    rcases hq.1.eq_or_lt with h|h
    · have he:q=0:=h.symm
      subst q
      have hW:ContinuousWithinAt (rootW d) (Icc 0 q₁) 0:=(rootW_cont d).mono (Icc_subset_Icc_right hq₁3) 0 ⟨le_rfl,hq₁.le⟩
      have hT:Tendsto (fun q=>parentRootW d k ξ q-rootW d q) (𝓝[Icc 0 q₁] 0) (𝓝 0):=by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (g:=fun q:ℝ=>16*(d:ℝ)^2*(k:ℝ)^2*q) (Eventually.of_forall fun q=>norm_nonneg _) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with q hq
          rcases hq.1.eq_or_lt with h|h
          · have he:q=0:=h.symm
            subst q
            rw [h0,sub_self,norm_zero];simp
          · exact parentRootW_error hd hk hξ h (hq.2.trans hq₁3) (hsmall ⟨h,hq.2⟩)
        · have hh:Continuous (fun q:ℝ=>16*(d:ℝ)^2*(k:ℝ)^2*q):=by fun_prop
          simpa using (hh.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
      have ht := hT.add hW.tendsto
      have he:(fun q=>parentRootW d k ξ q-rootW d q+rootW d q)=parentRootW d k ξ:=by funext q;ring
      rwa [he,zero_add,←h0] at ht
    · refine ((hc.congr hEq) q ⟨h,hq.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h),self_mem_nhdsWithin] with q' h' h'q
      exact ⟨h',h'q.2⟩
  · intro q hq
    rcases hq.1.eq_or_lt with h|h
    · have he:q=0:=h.symm
      subst q
      rw [h0]
      exact rootW_bounds hd le_rfl (by norm_num)
    · obtain ⟨_,_,hRe,hNorm,_⟩:=actual_negative_mark_geometry hd hk hξ h (hsmall ⟨h,hq.2⟩)
      rw [hEq q ⟨h,hq.2⟩]
      change δd d≤(stageChi q (marks d ξ q k)).re ∧ ‖stageChi q (marks d ξ q k)‖≤1-δd d
      rw [stageChi_eq_coord h]
      unfold δd
      have hh:1/(4*((d:ℝ)+1))≤1/(2*((d:ℝ)+1)):=one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ⟨hRe,by linarith⟩
  · intro q hq j hj
    rcases eq_or_ne j 0 with rfl|hj0
    · exact Or.inl (stageChi_initial hq.1 _ _)
    · obtain ⟨_,_,_,_,hPrior,_,_⟩:=actual_stage_C_mark_controls hd hk hξ hq.1 (hsmall hq)
      obtain ⟨_,hLin,_,_⟩:=orbit_marks_control hd hk hξ hq.1 (hsmall hq)
      rcases hPrior j hj with h|h
      · exact Or.inl h
      · change ‖stageChi q (marks d ξ q j)-1‖≤δd d/8 at h
        exact Or.inr ⟨by change ‖stageChi q (marks d ξ q j)-1‖≤_;rw [stageChi_eq_coord hq.1];exact hLin j (by omega) hj,h⟩

end GeneralMultibrot.ActualMotionQuasisymmetry
