/- Uniform near-identity on a single compact round collar is enough
for the exact zero-twist calibration hypotheses, including the
strict target return cap. No phase-lift choice is left. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSameLabelRoundComparison
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitiveNearIdentityRoundLog

theorem actual_small_principal_log_collar
    {d:ℕ}(hd:2≤d){r a t b R Rcap:ℝ}
    (hr:1<r)(hra:r<a)(hat:a<t)(htb:t<b)(hbR:b<R)(htcap:t<Rcap):
    ∃η>0,∀A:ℂ→ℂ,ContinuousOn A {w:ℂ|a≤‖w‖∧‖w‖≤b}→
      (∀w,a≤‖w‖→‖w‖≤b→‖A w-w‖<η)→
      (∀w,a≤‖w‖→‖w‖≤b → r<‖A w‖∧‖A w‖<R)∧
      (∀w,‖w‖=t→‖A w‖<Rcap)∧
      ∃L:ℂ→ℂ,ContinuousOn L {w:ℂ|a≤‖w‖∧‖w‖≤b}∧
        (∀w,a≤‖w‖→‖w‖≤b→Complex.exp (L w)=A w/w)∧
        ∀w,a≤‖w‖→‖w‖≤b→‖L w‖<Real.pi/(2*(d:ℝ)):=by
  have hd0:0<(d:ℝ):=by exact_mod_cast (by omega:0<d)
  have hδ:0<Real.pi/(2*(d:ℝ)):=by positivity
  have hLogAt:ContinuousAt Complex.log (1:ℂ):=
    continuousAt_clog Complex.one_mem_slitPlane
  obtain ⟨δ,hδ0,hLog⟩:=Metric.continuousAt_iff.1 hLogAt _ hδ
  let η:=min (a-r) (min (R-b) (min (Rcap-t) (min (a/2) (δ*a))))
  have ha:0<a:=zero_lt_one.trans (hr.trans hra)
  have hη:0<η:=lt_min (sub_pos.2 hra) (lt_min (sub_pos.2 hbR)
    (lt_min (sub_pos.2 htcap) (lt_min (by positivity) (mul_pos hδ0 ha))))
  refine ⟨η,hη,?_⟩
  intro A hA hClose
  have hη1:η≤a-r:=min_le_left _ _
  have hη2:η≤R-b:=(min_le_right _ _).trans (min_le_left _ _)
  have hη3:η≤Rcap-t:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη4:η≤a/2:=(min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hη5:η≤δ*a:=(min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hBounds (w:ℂ)(hwA:a≤‖w‖)(hwB:‖w‖≤b):r<‖A w‖∧‖A w‖<R:=by
    have hC:=hClose w hwA hwB
    have hRev:‖w‖≤‖A w-w‖+‖A w‖:=by
      have hh:=norm_sub_le (A w) (A w-w)
      rw[show A w-(A w-w)=w by ring] at hh
      linarith
    have hUp:‖A w‖≤‖A w-w‖+‖w‖:=by
      have hh:=norm_add_le (A w-w) w
      rwa[sub_add_cancel] at hh
    constructor <;> linarith
  have hSphere (w:ℂ)(hw:‖w‖=t):‖A w‖<Rcap:=by
    have hC:=hClose w (hw.symm ▸ hat.le) (hw.symm ▸ htb.le)
    have hUp:=norm_add_le (A w-w) w
    rw[sub_add_cancel,hw] at hUp
    linarith
  let C:Set ℂ:={w:ℂ|a≤‖w‖∧‖w‖≤b}
  let Q (w:ℂ):ℂ:=A w/w
  let L (w:ℂ):ℂ:=Complex.log (Q w)
  have hz (w:ℂ)(hw:w∈C):w≠0:=norm_pos_iff.1 (ha.trans_le hw.1)
  have hQ:ContinuousOn Q C:=hA.div continuous_id.continuousOn hz
  have hRat (w:ℂ)(hw:w∈C):‖Q w-1‖<1/2∧‖Q w-1‖<δ:=by
    have hN:0<‖w‖:=ha.trans_le hw.1
    have he:‖Q w-1‖=‖A w-w‖/‖w‖:=by
      rw[show Q w-1=(A w-w)/w by dsimp[Q];field_simp[hz w hw],norm_div]
    rw[he]
    exact ⟨(div_lt_iff₀ hN).2 ((hClose w hw.1 hw.2).trans_le
      (hη4.trans (by linarith [hw.1]))),
      (div_lt_iff₀ hN).2 ((hClose w hw.1 hw.2).trans_le
      (hη5.trans (mul_le_mul_of_nonneg_left hw.1 hδ0.le)))⟩
  have hReg (w:ℂ)(hw:w∈C):Q w∈Complex.slitPlane∧Q w≠0:=by
    have hh:=Complex.abs_re_le_norm (Q w-1)
    rw[Complex.sub_re,Complex.one_re] at hh
    have hRe:0<(Q w).re:=by linarith[(hRat w hw).1,neg_le_abs ((Q w).re-1)]
    exact ⟨Or.inl hRe,fun he=>by rw[he,Complex.zero_re] at hRe;exact (lt_irrefl _) hRe⟩
  have hL:ContinuousOn L C:=fun w hw=>
    ((continuousAt_clog (hReg w hw).1).comp_continuousWithinAt (hQ w hw))
  refine ⟨hBounds,hSphere,L,hL,?_,?_⟩
  · intro w hwA hwB
    exact Complex.exp_log (hReg w ⟨hwA,hwB⟩).2
  · intro w hwA hwB
    have hh:=hLog (show dist (Q w) 1<δ by rw[dist_eq_norm];exact (hRat w ⟨hwA,hwB⟩).2)
    simpa[L,dist_eq_norm,Complex.log_one] using hh
end GeneralMultibrot.ActualPrimitiveNearIdentityRoundLog
