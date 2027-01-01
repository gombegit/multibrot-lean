/- A holomorphic disk map with no fixed point has no interior
accumulation of an orbit. The proof uses exact Schwarz-Pick equality
and the already verified strip model of a fixed-point-free disk
automorphism; no Fatou classification is assumed. -/
module
public import GeneralMultibrot.UnboundedCenterPick
public import GeneralMultibrot.CanonicalDeckStrip

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCenterPick GeneralMultibrot.CanonicalStripAutomorphism
namespace GeneralMultibrot.ActualAKLSDiskEscape
set_option maxHeartbeats 2500000

/-- The equality case of Schwarz-Pick at two distinct actual points. -/
theorem actual_disk_automorphism_of_pick_eq {F:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F (ball (0:ℂ) 1))
    (hM:MapsTo F (ball (0:ℂ) 1) (ball (0:ℂ) 1))
    {a b:ℂ}(ha:‖a‖ < 1)(hb:‖b‖ < 1)(hab:a≠b)
    (hEq:‖φ (F a) (F b)‖=‖φ a b‖):∃ G:ℂ→ℂ,Aut F G:=by
  let g:ℂ→ℂ:=fun z=>φ (F a) (F (φ (-a) z))
  have hM' (z:ℂ)(hz:‖z‖ < 1):‖F z‖ < 1:=mem_ball_zero_iff.1 (hM (mem_ball_zero_iff.2 hz))
  have hfa:=hM' a ha
  have han:‖-a‖ < 1:=by simpa using ha
  have hfan:‖-F a‖ < 1:=by simpa using hfa
  have h0:g 0=0:=by simp [g,φ]
  have hgd:DifferentiableOn ℂ g (ball (0:ℂ) 1):=(φ_diff hfa).comp
    (hF.comp (φ_diff han) (fun w hw=>mem_ball_zero_iff.2 (φ_lt han (mem_ball_zero_iff.1 hw))))
    (fun w hw=>hM (mem_ball_zero_iff.2 (φ_lt han (mem_ball_zero_iff.1 hw))))
  have hgm:MapsTo g (ball (0:ℂ) 1) (ball (0:ℂ) 1):=fun w hw=>
    mem_ball_zero_iff.2 (φ_lt hfa (hM' _ (φ_lt han (mem_ball_zero_iff.1 hw))))
  let v:=φ a b
  have hv:‖v‖ < 1:=φ_lt ha hb
  have hv0:v≠0:=by
    intro he
    have h:=φ_neg ha hb
    rw [show φ a b=v from rfl,he] at h
    exact hab (by simpa [φ] using h)
  have hNorm:‖g v‖=‖v‖:=by simpa [g,v,φ_neg ha hb] using hEq
  obtain ⟨k,hk,hG⟩:=affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (R₂:=1)
    hgd (by rw [h0];exact hgm.mono_right ball_subset_closedBall)
      ⟨v,mem_ball_zero_iff.2 hv,by rw [dslope_of_ne _ hv0,slope_def_field,h0,sub_zero,sub_zero,
        norm_div,hNorm,div_self (norm_ne_zero_iff.2 hv0),div_one]⟩
  have hRot(z:ℂ)(hz:‖z‖ < 1):φ (F a) (F z)=k*φ a z:=by
    have hvz:=hG (mem_ball_zero_iff.2 (φ_lt ha hz))
    change g (φ a z)=g 0+(φ a z-0) • k at hvz
    rw [h0,zero_add,sub_zero,smul_eq_mul,mul_comm] at hvz
    simpa only [g,φ_neg ha hz] using hvz
  have hk1:‖k‖=1:=by simpa using hk
  have hk0:k≠0:=norm_ne_zero_iff.1 (by rw [hk1];exact one_ne_zero)
  let G:ℂ→ℂ:=fun w=>φ (-a) (φ (F a) w/k)
  have hDiv(z:ℂ)(hz:‖z‖ < 1):‖φ (F a) z/k‖ < 1:=by
    rw [norm_div,hk1,div_one];exact φ_lt hfa hz
  have hGd:DifferentiableOn ℂ G (ball (0:ℂ) 1):=
    (φ_diff han).comp ((φ_diff hfa).div_const k) (fun w hw=>mem_ball_zero_iff.2 (hDiv w (mem_ball_zero_iff.1 hw)))
  have hGm:MapsTo G (ball (0:ℂ) 1) (ball (0:ℂ) 1):=fun w hw=>
    mem_ball_zero_iff.2 (φ_lt han (hDiv w (mem_ball_zero_iff.1 hw)))
  refine ⟨G,⟨hF,hM,hGd,hGm,?_,?_⟩⟩
  · intro z hz
    dsimp [G]
    rw [hRot z (mem_ball_zero_iff.1 hz),mul_comm k, mul_div_cancel_right₀ _ hk0]
    exact φ_neg ha (mem_ball_zero_iff.1 hz)
  · intro w hw
    have hw':‖w‖ < 1:=mem_ball_zero_iff.1 hw
    have hEq':φ a (G w)=φ (F a) w/k:=by
      simpa only [G,neg_neg] using φ_neg han (hDiv w hw')
    have h:=hRot (G w) (mem_ball_zero_iff.1 (hGm hw))
    rw [hEq',mul_div_cancel₀ _ hk0] at h
    have h1:=φ_neg hfa (hM' (G w) (mem_ball_zero_iff.1 (hGm hw)))
    rw [h] at h1
    exact h1.symm.trans (φ_neg hfa hw')

/-- Fixed-point-free disk automorphism has no interior cluster because
its genuine strip coordinate translates by the nonzero period. -/
theorem actual_automorphism_no_interior_subsequence {F G:ℂ→ℂ}(hAut:Aut F G)
    (hNoFix:∀z∈ball (0:ℂ) 1,F z≠z){z a:ℂ}
    (hz:z∈ball (0:ℂ) 1)(ha:a∈ball (0:ℂ) 1)
    {s:ℕ→ℕ}(hs:Tendsto s atTop atTop)
    (hLim:Tendsto (fun j=>F^[s j] z) atTop (𝓝 a)):False:=by
  obtain ⟨J,_,χ,ξ,_,_,hξ,hξm,h1,h2,hStep⟩:=
    GeneralMultibrot.CanonicalDeckStrip.exists_strip hAut hNoFix
  have hAll(j:ℕ):F^[j] z∈ball (0:ℂ) 1:=(hAut.maps.iterate j) hz
  have hShift(w:ℂ)(hw:w∈ball (0:ℂ) 1):ξ (F w)=ξ w+2*(Real.pi:ℂ)*I:=by
    have hξw:=hξm hw
    have hξw':ξ w+2*(Real.pi:ℂ)*I∈re ⁻¹' J:=by
      change (ξ w+2*(Real.pi:ℂ)*I).re∈J
      simpa using hξw
    calc ξ (F w)=ξ (F (χ (ξ w))):=congrArg (fun u=>ξ (F u)) (h2 w hw).symm
         _=ξ (χ (ξ w+2*(Real.pi:ℂ)*I)):=congrArg ξ (hStep (ξ w) hξw).symm
         _=_:=h1 _ hξw' 
  have hIm(j:ℕ):(ξ (F^[j] z)).im=(ξ z).im+j*(2*Real.pi):=by
    induction j with
    | zero=>simp
    | succ j ih=>
      rw [iterate_succ_apply',hShift _ (hAll j),add_im,ih]
      push_cast
      simp [mul_im]
      ring
  have hc:ContinuousAt ξ a:=hξ.continuousOn.continuousAt (isOpen_ball.mem_nhds ha)
  have hL:=((continuous_im.continuousAt.comp hc).tendsto.comp hLim)
  have hGoing:Tendsto (fun j:ℕ=>(ξ (F^[s j] z)).im) atTop atTop:=by
    have hn:Tendsto (fun j:ℕ=>(s j:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hs
    have hm:=hn.const_mul_atTop (show 0 < 2*Real.pi by positivity)
    have hA:=hm.atTop_add (g:=fun _ :ℕ=>(ξ z).im) tendsto_const_nhds
    refine hA.congr ?_
    intro j
    rw [hIm]
    ring
  exact not_tendsto_atTop_of_tendsto_nhds hL hGoing

/-- Every actual disk-map orbit without a fixed point approaches
the boundary circle. -/
theorem actual_fixedPointFree_disk_escape {F:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F (ball (0:ℂ) 1))
    (hM:MapsTo F (ball (0:ℂ) 1) (ball (0:ℂ) 1))
    (hNoFix:∀z∈ball (0:ℂ) 1,F z≠z){z:ℂ}(hz:z∈ball (0:ℂ) 1):
    Tendsto (fun j:ℕ=>‖F^[j] z‖) atTop (𝓝 1):=by
  let w:ℕ→ℂ:=fun j=>F^[j] z
  have hw(j:ℕ):‖w j‖ < 1:=mem_ball_zero_iff.1 ((hM.iterate j) hz)
  have hStep(j:ℕ):w (j+1)=F (w j):=iterate_succ_apply' F j z
  let δ:ℕ→ℝ:=fun j=>‖φ (w j) (w (j+1))‖
  have hδ:Antitone δ:=antitone_nat_of_succ_le fun j=>by
    change ‖φ (w (j+1)) (w (j+1+1))‖ ≤ ‖φ (w j) (w (j+1))‖
    have h:=φ_le hF (fun v hv=>mem_ball_zero_iff.1 (hM (mem_ball_zero_iff.2 hv)))
      (hw (j+1)) (hw j)
    rw [←hStep j,←hStep (j+1)] at h
    exact h
  have hδLim:Tendsto δ atTop (𝓝 (⨅j,δ j)):=
    tendsto_atTop_ciInf hδ ⟨0,by rintro _ ⟨j,rfl⟩;exact norm_nonneg _⟩
  apply tendsto_order.2
  refine ⟨?_,fun r hr=>Eventually.of_forall fun j=>(hw j).trans hr⟩
  intro r hr
  by_contra hn
  obtain ⟨s,hs,hSr⟩:=exists_seq_forall_of_frequently (not_eventually.1 hn)
  have hSC(j:ℕ):w (s j)∈closedBall (0:ℂ) r:=mem_closedBall_zero_iff.2 (le_of_not_gt (hSr j))
  obtain ⟨a,ha,t,ht,hTL⟩:=(isCompact_closedBall (0:ℂ) r).tendsto_subseq hSC
  let p:ℕ→ℕ:=s∘t
  have hp:Tendsto p atTop atTop:=hs.comp ht.tendsto_atTop
  have hLim:Tendsto (fun j=>w (p j)) atTop (𝓝 a):=hTL
  have haD:‖a‖ < 1:=(mem_closedBall_zero_iff.1 ha).trans_lt hr
  have hFc:ContinuousAt F a:=hF.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 haD))
  have hFa:‖F a‖ < 1:=mem_ball_zero_iff.1 (hM (mem_ball_zero_iff.2 haD))
  have hFFc:ContinuousAt F (F a):=hF.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hFa))
  have hFFa:‖F (F a)‖ < 1:=mem_ball_zero_iff.1 (hM (mem_ball_zero_iff.2 hFa))
  have hL1:Tendsto (fun j=>w (p j+1)) atTop (𝓝 (F a)):=by
    simpa only [hStep,Function.comp_def] using hFc.tendsto.comp hLim
  have hL2:Tendsto (fun j=>w (p j+1+1)) atTop (𝓝 (F (F a))):=by
    simpa only [hStep,Function.comp_def] using hFFc.tendsto.comp hL1
  have hPcont(x y:ℂ)(hx:‖x‖ < 1)(hy:‖y‖ < 1):
      ContinuousAt (fun q:ℂ × ℂ=>‖φ q.1 q.2‖) (x,y):=by
    have hden:1-conj x*y≠0:=den_ne hx hy
    unfold φ
    fun_prop (disch:=assumption)
  have hD1:Tendsto (fun j=>δ (p j)) atTop (𝓝 ‖φ a (F a)‖):=
    (hPcont a (F a) haD hFa).tendsto.comp (hLim.prodMk_nhds hL1)
  have hD2:Tendsto (fun j=>δ (p j+1)) atTop (𝓝 ‖φ (F a) (F (F a))‖):=
    (hPcont (F a) (F (F a)) hFa hFFa).tendsto.comp (hL1.prodMk_nhds hL2)
  have he1:=tendsto_nhds_unique hD1 (hδLim.comp hp)
  have he2:=tendsto_nhds_unique hD2 (hδLim.comp ((tendsto_add_atTop_nat 1).comp hp))
  obtain ⟨G,hAut⟩:=actual_disk_automorphism_of_pick_eq hF hM haD hFa
    (Ne.symm (hNoFix a (mem_ball_zero_iff.2 haD))) (he2.trans he1.symm)
  exact actual_automorphism_no_interior_subsequence hAut hNoFix hz (mem_ball_zero_iff.2 haD) hp hLim

end GeneralMultibrot.ActualAKLSDiskEscape
