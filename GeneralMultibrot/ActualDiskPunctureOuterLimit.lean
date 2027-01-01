/- Uniform first-order boundary agreement of the actual finite-
punctured disk hyperbolic density with the ordinary disk.
Only the upper area gain is needed for the Covering Law, so this
simple disk-automorphism estimate suffices; no annulus metric. -/
module
public import GeneralMultibrot.ActualDiskPunctureCurvature

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.ActualDiskPunctureOuterLimit
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualDiskPunctureCurvature
set_option maxHeartbeats 3000000

theorem punctures_inside_smaller_disk (Q:Finset ℂ)(hQ:(Q:Set ℂ)⊆D):
    ∃r:ℝ,0<r∧r<1∧∀q∈Q,‖q‖<r:=by
  classical
  induction Q using Finset.induction_on with
  | empty=>exact ⟨1/2,by norm_num,by norm_num,by simp⟩
  | @insert q Q hnot ih=>
      have hq:‖q‖<1:=mem_ball_zero_iff.1 (hQ (Finset.mem_insert_self _ _))
      obtain ⟨r,hr,hr1,hR⟩:=ih (fun x hx=>hQ (Finset.mem_insert_of_mem hx))
      let t:ℝ:=max r ((1+‖q‖)/2)
      refine ⟨t,hr.trans_le (le_max_left _ _),max_lt hr1 (by linarith),?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl|hh
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · exact (hR x hh).trans_le (le_max_left _ _)

/-- True physical pseudohyperbolic disk displacement estimate. -/
theorem ordinary_disk_mob_displacement {z w:ℂ}{t:ℝ}
    (hz:‖z‖<1)(ht:0<t)(ht1:t<1)(hw:‖w‖≤t):
    ‖mob z w-z‖≤(1-‖z‖^2)/(1-t):=by
  have hw1:=hw.trans_lt ht1
  have hden:=mob_den hz hw1
  have hnum:mob z w-z=((1-‖z‖^2:ℝ):ℂ)*w/(1+conj z*w):=by
    apply (eq_div_iff hden).2
    rw [sub_mul]
    change ((w+z)/(1+conj z*w))*(1+conj z*w)-z*(1+conj z*w)=_
    rw [div_mul_cancel₀ _ hden]
    have hc:z*conj z=((‖z‖^2:ℝ):ℂ):=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [show z*(1+conj z*w)=z+(z*conj z)*w by ring,hc]
    push_cast
    ring
  have hr:0<1-‖z‖^2:=by nlinarith [norm_nonneg z]
  have hd:1-t≤‖1+conj z*w‖:=by
    have hh:‖conj z*w‖≤t:=by
      rw [norm_mul,Complex.norm_conj]
      have hmul:=mul_le_mul_of_nonneg_right hz.le (norm_nonneg w)
      simpa using hmul.trans (by simpa using hw)
    have htri:=norm_sub_le (1+conj z*w) (conj z*w)
    rw [add_sub_cancel_right,norm_one] at htri
    linarith
  rw [hnum,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have hP:0<1-t:=sub_pos.mpr ht1
  have hD:0<‖1+conj z*w‖:=norm_pos_iff.2 hden
  apply (div_le_div_iff₀ hD hP).2
  have h1:=mul_le_mul_of_nonneg_left (show ‖w‖≤1 by linarith) hr.le
  have h2:=mul_le_mul_of_nonneg_right h1 hP.le
  have h3:=mul_le_mul_of_nonneg_left hd hr.le
  nlinarith

/-- Exact uniform vanishing at the disk boundary. -/
theorem actual_disk_puncture_outer_ratio_limit (Q:Finset ℂ)(hQ:(Q:Set ℂ)⊆D)
    (ε:ℝ)(he:0<ε):
    ∃R:ℝ,0<R∧R<1∧∀z:ℂ,R<‖z‖→‖z‖<1→
      z∈X Q∧0≤u Q z∧u Q z<ε:=by
  obtain ⟨r,hr,hr1,hQr⟩:=punctures_inside_smaller_disk Q hQ
  let t:ℝ:=Real.exp (-ε/2)
  have ht:0<t:=Real.exp_pos _
  have ht1:t<1:=Real.exp_lt_one_iff.2 (by linarith)
  have hT:0<1-t:=sub_pos.mpr ht1
  let δ:ℝ:=(1-r)*(1-t)/8
  have hδ:0<δ:=by dsimp [δ];positivity
  have hδR:δ≤(1-r)/8:=by dsimp [δ];nlinarith [mul_nonneg (sub_nonneg.mpr hr1.le) ht.le]
  let R:ℝ:=1-δ
  have hR:0<R:=by dsimp [R];linarith
  have hR1:R<1:=by dsimp [R];linarith
  refine ⟨R,hR,hR1,?_⟩
  intro z hzr hz1
  have hden:0<1-‖z‖^2:=by nlinarith [norm_nonneg z]
  have hzD:z∈D:=mem_ball_zero_iff.2 hz1
  have hgap:1-‖z‖^2≤2*δ:=by
    have h1:1-‖z‖<δ:=by dsimp [R] at hzr;linarith
    nlinarith [sq_nonneg (1-‖z‖)]
  let g:ℂ→ℂ:=fun w=>mob z ((t:ℂ)*w)
  have hgMaps:MapsTo g D (X Q):=by
    intro w hw
    have hw':‖w‖<1:=mem_ball_zero_iff.1 hw
    have htw:‖(t:ℂ)*w‖≤t:=by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
      simpa using (mul_le_mul_of_nonneg_left hw'.le ht.le)
    have hmob:=ordinary_disk_mob_displacement hz1 ht ht1 htw
    have hB:‖g w-z‖≤(1-r)/4:=by
      refine hmob.trans ?_
      apply (div_le_iff₀ hT).2
      dsimp [δ] at hgap
      nlinarith
    have hTri:=norm_sub_norm_le z (g w)
    rw [norm_sub_rev] at hTri
    have hgR:r<‖g w‖:=by dsimp [R] at hzr;linarith
    have hg1:‖g w‖<1:=norm_mob_lt hz1 (htw.trans_lt ht1)
    exact ⟨mem_ball_zero_iff.2 hg1,fun h=>not_lt_of_gt hgR (hQr _ h)⟩
  have hg0:g 0=z:=by simp [g,mob_zero]
  have hzX:z∈X Q:=hg0 ▸ hgMaps (mem_ball_self one_pos)
  refine ⟨hzX,u_nonneg Q hzX,?_⟩
  have hgDiff:DifferentiableOn ℂ g D:=by
    apply (differentiableOn_mob hz1).comp (by fun_prop)
    intro w hw
    apply mem_ball_zero_iff.2
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    have hw':=mem_ball_zero_iff.1 hw
    exact (mul_lt_mul_of_pos_left hw' ht).trans_le (by simpa using ht1.le)
  have hgDeriv:HasDerivAt g (((1-‖z‖^2:ℝ):ℂ)*(t:ℂ)) 0:=by
    have h1:HasDerivAt (fun w:ℂ=>(t:ℂ)*w) (t:ℂ) 0:=by simpa using (hasDerivAt_id' (0:ℂ)).const_mul (t:ℂ)
    have hm:HasDerivAt (mob z) ((1-‖z‖^2:ℝ):ℂ) ((fun w:ℂ=>(t:ℂ)*w) 0):=by simpa using hasDerivAt_mob z
    exact hm.comp 0 h1
  have hM:=lam_mul_le hgDiff hgMaps (mem_ball_self one_pos)
  rw [hg0,hgDeriv.deriv,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hden.le,Real.norm_of_nonneg ht.le] at hM
  simp only [norm_zero,zero_pow (by decide:2≠0),sub_zero,div_one] at hM
  have hLam:lam (X Q) z≤lam D z/t:=by
    rw [lam_disk hzD]
    apply (le_div_iff₀ ht).2
    apply (le_div_iff₀ hden).2
    nlinarith
  have hPD:0<lam D z:=(disk_facts hzD).1
  have hPX:0<lam (X Q) z:=(punctured_disk_facts Q hzX).1
  have hlog:=Real.log_le_log hPX hLam
  rw [Real.log_div hPD.ne' ht.ne'] at hlog
  have hlogt:Real.log t=-ε/2:=by dsimp [t];rw [Real.log_exp]
  dsimp [u]
  linarith

end GeneralMultibrot.ActualDiskPunctureOuterLimit
