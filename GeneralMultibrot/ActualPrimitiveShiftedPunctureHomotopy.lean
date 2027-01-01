/- Actual fourth root-stage homotopy. The only shifted puncture
is the critical phase's endpoint, carried along its actual radial
path inside the selected Jordan collar. The remaining marks are
untouched; the exact inverse collapse is joined by relative
physical puncture extrusion. Reconstructed draft. -/
module
public import GeneralMultibrot.ActualPrimitiveRelativeCollapseInverse
public import GeneralMultibrot.ActualPrimitiveLinkedRootChain
public import GeneralMultibrot.ActualPrimitiveFinitePointBump
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric
open Function hiding extend
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveMarkedRootStage
open GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
open GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
open GeneralMultibrot.ActualPrimitiveRelativePunctureExtrusion
open GeneralMultibrot.ActualPrimitiveFinitePointBump
open GeneralMultibrot.ActualPrimitiveLinkedRootChain
namespace GeneralMultibrot.ActualPrimitiveShiftedPunctureHomotopy
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

theorem actual_unit_shift_inside {v z:ℂ}(hv:‖v‖<1)(hz:‖z‖<1):
    ‖bump 1 0 v z‖<1:=by
  have hcut:cut 1 0 z=1-‖z‖:=by simp[cut,dist_zero_right,max_eq_right (sub_nonneg.2 hz.le)]
  rw[bump,hcut,sub_zero]
  calc
    _≤‖z‖+‖(1-‖z‖) • v‖:=norm_add_le _ _
    _=‖z‖+(1-‖z‖)*‖v‖:=by rw[norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hz.le)]
    _<1:=by nlinarith[mul_lt_mul_of_pos_left hv (sub_pos.2 hz)]

theorem actual_unit_shift_avoids {v z:ℂ}(hv:‖v‖<1)(hz:z≠0):
    bump 1 0 v z≠v:=by
  intro he
  by_cases h:‖z‖<1
  · have hcut:cut 1 0 z=1-‖z‖:=by simp[cut,dist_zero_right,max_eq_right (sub_nonneg.2 h.le)]
    rw[bump,hcut,sub_zero] at he
    have hEq:z=‖z‖ • v:=by
      calc
        z=v-(1-‖z‖) • v:=eq_sub_of_add_eq he
        _=‖z‖ • v:=by rw[sub_smul,one_smul];abel
    have hp:0<‖z‖:=norm_pos_iff.2 hz
    have hN:=congrArg norm hEq
    rw[norm_smul,Real.norm_eq_abs,abs_of_nonneg hp.le] at hN
    nlinarith[mul_lt_mul_of_pos_left hv hp]
  · have hOut:=bump_off (r:=1) zero_lt_one 0 v z (by rw[dist_zero_right];exact le_of_not_gt h)
    rw[hOut] at he
    exact h (he.symm▸hv)

theorem actual_shifted_puncture_homotopy {d p:ℕ}(hp:0<p){a c:ℂ}
    (M:Motion d p a c){U K:Fin p→Set ℂ}(F:Family U K)
    (hMark:∀i:Fin p,F.mark i=criticalOrbit d c i.val)
    (hReturn:criticalOrbit d c p∈K ⟨0,hp⟩)
    (hΓ:∀t∈Icc (0:ℝ) 1,
      M.Γ (0,t)=(F.D ⟨0,hp⟩).β (t • (F.D ⟨0,hp⟩).β.symm (criticalOrbit d c p))):
    Htp (oldMarks d p c) (newMarks d p c) (fun z=>M.Θ ((0,1),M.J ((0,0),z))) F.sigma:=by
  let i₀:Fin p:=⟨0,hp⟩
  let D:=F.D i₀
  let v:=D.β.symm (criticalOrbit d c p)
  have hβ:D.β 0=0:=by simpa[Family.mark,GeneralMultibrot.ActualPrimitiveLocalCollapse.Data.x,i₀,D] using hMark i₀
  have hv:‖v‖<1:=by
    have hU:criticalOrbit d c p∈U i₀:=D.sub hReturn
    rw[D.disk] at hU
    obtain ⟨z,hz,he⟩:=hU
    change ‖D.β.symm (criticalOrbit d c p)‖<1
    rw[←he,D.β.symm_apply_apply]
    exact mem_ball_zero_iff.1 hz
  have hP:F.punct=oldMarks d p c:=by
    ext z
    constructor
    · intro hz i hi he
      exact hz ⟨⟨i,hi⟩,(hMark ⟨i,hi⟩).trans he.symm⟩
    · intro hz
      rintro ⟨i,hi⟩
      exact hz i.val i.isLt (hi.symm.trans (hMark i))
  let MM:ℝ × ℂ→ℂ:=fun q=>D.β (bump 1 0 (q.1 • v) (D.β.symm q.2))
  have hMMc:Continuous MM:=by
    have h:Continuous (fun q:ℝ × ℂ=>(((0:ℂ),q.1 • v),D.β.symm q.2)):=
      (continuous_const.prodMk (continuous_fst.smul continuous_const)).prodMk
        (D.β.symm.continuous.comp continuous_snd)
    exact D.β.continuous.comp ((bump_continuous 1).comp h)
  have hMM0(z:ℂ):MM (0,z)=z:=by simp[MM,bump,D.β.apply_symm_apply]
  have hMMoff(t:ℝ){z:ℂ}(hz:z∉U i₀):MM (t,z)=z:=by
    have hB:1≤‖D.β.symm z‖:=by
      by_contra! he
      apply hz
      rw[D.disk]
      exact ⟨D.β.symm z,mem_ball_zero_iff.2 he,D.β.apply_symm_apply z⟩
    unfold MM
    rw[bump_off (r:=1) zero_lt_one _ _ _ (by simpa using hB),D.β.apply_symm_apply]
  have hMMavoid {t:ℝ}(ht:t∈Icc 0 1){z:ℂ}(hz:z∈oldMarks d p c):
      MM (t,z) ≠ M.Γ (0,t) ∧ (∀ i : ℕ, 0 < i → i < p → MM (t,z) ≠ criticalOrbit d c i):=by
    have hv':‖t • v‖<1:=by rw[norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1];exact
      (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
    have hw:D.β.symm z≠0:=by
      intro he
      have eq:=congrArg D.β he
      rw[D.β.apply_symm_apply,hβ] at eq
      exact hz 0 hp (by simpa using eq)
    have h₀:MM (t,z)≠M.Γ (0,t):=by
      intro he
      rw[hΓ t ht] at he
      exact actual_unit_shift_avoids hv' hw (D.β.injective he)
    refine ⟨h₀,?_⟩
    intro i hi hip he
    by_cases hU:z∈U i₀
    · have hzB:‖D.β.symm z‖<1:=by
        rw[D.disk] at hU
        obtain ⟨w,hw,hwz⟩:=hU
        rw[←hwz,D.β.symm_apply_apply];exact mem_ball_zero_iff.1 hw
      have hIn:MM (t,z)∈U i₀:=by
        rw[D.disk]
        exact ⟨_,mem_ball_zero_iff.2 (actual_unit_shift_inside hv' hzB),rfl⟩
      let j:Fin p:=⟨i,hip⟩
      have hjN:i₀≠j:=fun e=>by
        have heq:0=i:=congrArg Fin.val e
        omega
      have hJ:criticalOrbit d c i∈U j:=(hMark j)▸(F.D j).sub (F.D j).root
      exact disjoint_left.1 (F.host_disjoint hjN) (he▸hIn) hJ
    · exact hz i hip ((hMMoff t hU).symm.trans he)
  let G:ℝ × ℂ→ℂ:=fun q=>M.Θ ((0,1),M.J ((0,q.1),MM q))
  have hGc:Continuous G:=M.ΘCont.comp (continuous_const.prodMk
    (M.JCont.comp (((continuous_const.prodMk continuous_fst)).prodMk hMMc)))
  have hG1:Htp (oldMarks d p c) (newMarks d p c)
      (fun z=>M.Θ ((0,1),M.J ((0,0),z))) (fun z=>MM (1,z)):=by
    refine ⟨G,hGc.continuousOn,?_,?_,?_⟩
    · intro z hz;change M.Θ ((0,1),M.J ((0,0),MM (0,z)))=_;rw[hMM0]
    · intro z hz;exact M.right 0 1 _
    · rintro ⟨t,z⟩ ⟨ht,hz⟩
      obtain ⟨h0,h1⟩:=hMMavoid ht hz
      have hJ:=M.inv_avoid (s:=0) (t:=t) (by simp) ht h0 (by simpa[M.cc0] using h1)
      have hW:=M.moving_top_avoid hp (s:=0) (by simp) hJ
      simpa[G,M.cc0] using hW
  have hMM1:MapsTo (fun z=>MM (1,z)) (oldMarks d p c) (newMarks d p c):=htp_map_right hG1
  have hSig:MapsTo F.sigma (oldMarks d p c) (newMarks d p c):=by
    intro z hz i hi hip he
    have h:=F.sigma_maps (hP.symm▸hz)
    by_cases hE:i=p
    · subst i;exact h (mem_iUnion.2 ⟨i₀,he.symm▸hReturn⟩)
    · let j:Fin p:=⟨i,lt_of_le_of_ne hip hE⟩
      exact h (mem_iUnion.2 ⟨j,he.symm▸(hMark j)▸(F.D j).root⟩)
  have hG2:Htp (oldMarks d p c) (newMarks d p c) (fun z=>MM (1,z)) F.sigma:=by
    rw[←hP]
    apply actual_relative_puncture_comparison F
    · exact (hMMc.comp (by fun_prop)).continuousOn
    · exact F.sigma_cont
    · exact hP.symm▸hMM1
    · exact hP.symm▸hSig
    · intro z hz
      change MM (1,z)=F.sigma z
      rw[hMMoff 1 (fun he=>hz (mem_iUnion.2 ⟨i₀,he⟩)),F.sigma_off z hz]
  exact htp_trans hG1 hG2

end GeneralMultibrot.ActualPrimitiveShiftedPunctureHomotopy
