/- Uniform Riemann-disk cap from genuine Euclidean relative room.
A connected compact core contains points at all intermediate radial
deficits. Harnack separates points with geometric deficits in the
physical plane; finite Euclidean area packing bounds their number.
No local connectivity or geometric paths within the compact core. -/
module
public import GeneralMultibrot.RayHarnack
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ComplexConjugate
open GeneralMultibrot.RayHarnack
namespace GeneralMultibrot.ActualPrimitiveUniformDiskCap
set_option maxHeartbeats 2400000

theorem actual_recovery_center_packing {l:ℕ}{p:ℂ}{s r:ℝ}
    (hs:0≤s)(hr:0<r)(x:Fin l→ℂ)
    (hB:∀i,dist (x i) p≤s)(hSep:∀i j,i≠j → 2*r≤dist (x i) (x j)):
    (l:ℝ)*r^2≤(s+r)^2:=by
  let B:=fun i:Fin l=>ball (x i) r
  have hDis:Pairwise (Disjoint on B):=by
    intro i j hij
    rw [Function.onFun,disjoint_left]
    intro z hz hw
    have hT:=dist_triangle (x i) z (x j)
    rw [dist_comm (x i) z] at hT
    have hi:dist z (x i)<r:=mem_ball.1 hz
    have hj:dist z (x j)<r:=mem_ball.1 hw
    linarith [hSep i j hij]
  have hInc:(⋃i,B i)⊆ball p (s+r):=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    have H:=dist_triangle z (x i) p
    have hi':dist z (x i)<r:=mem_ball.1 hi
    exact mem_ball.2 (by linarith [hB i])
  have hMeasure:=measure_mono (μ:=(volume:Measure ℂ)) hInc
  rw [measure_iUnion hDis (fun _=>measurableSet_ball),tsum_fintype] at hMeasure
  have hπ:(↑NNReal.pi:ℝ≥0∞)=ENNReal.ofReal π:=by rw [←ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi]
  have hEq:∀i,volume (B i)=ENNReal.ofReal π*(ENNReal.ofReal r)^2:=by
    intro i;rw [Complex.volume_ball,hπ,mul_comm]
  rw [show volume (ball p (s+r))=ENNReal.ofReal π*(ENNReal.ofReal (s+r))^2 by rw [Complex.volume_ball,hπ,mul_comm]] at hMeasure
  simp_rw [hEq] at hMeasure
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hMeasure
  have hTop:ENNReal.ofReal π*(ENNReal.ofReal (s+r))^2≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have H:=ENNReal.toReal_mono hTop hMeasure
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_mul,ENNReal.toReal_ofReal Real.pi_pos.le,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal Real.pi_pos.le,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity :0≤s+r)] at H
  have H':π*((l:ℝ)*r^2)≤π*(s+r)^2:=by nlinarith [H]
  exact (mul_le_mul_iff_left₀ Real.pi_pos).1 (by simpa [mul_comm] using H')

/-- Harnack gives a factor-three lower bound on the radial
deficit under any genuine holomorphic disk-valued map. -/
theorem actual_disk_deficit_local {ψ:ℂ→ℂ}{z w:ℂ}{r:ℝ}(hr:0<r)
    (hD:DifferentiableOn ℂ ψ (ball z r))
    (hM:MapsTo ψ (ball z r) (ball 0 1))
    (hw:dist w z≤r/2):
    1-‖ψ z‖≤3*(1-‖ψ w‖):=by
  have hz: z∈ball z r:=mem_ball_self hr
  have hwB:w∈ball z r:=mem_ball.2 (hw.trans_lt (half_lt_self hr))
  have hzN:‖ψ z‖<1:=mem_ball_zero_iff.1 (hM hz)
  have hwN:‖ψ w‖<1:=mem_ball_zero_iff.1 (hM hwB)
  by_cases hn:ψ w=0
  · rw[hn,norm_zero];linarith[norm_nonneg (ψ z)]
  have hp:0<‖ψ w‖:=norm_pos_iff.2 hn
  let η:=conj (ψ w)/(‖ψ w‖:ℂ)
  have hη:‖η‖=1:=by
    dsimp[η]
    rw[norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']
  have hηW:η*ψ w=(‖ψ w‖:ℂ):=by
    have hpC:(‖ψ w‖:ℂ)≠0:=by exact_mod_cast hp.ne'
    apply (mul_right_cancel₀ hpC)
    calc η*ψ w*(‖ψ w‖:ℂ)=conj (ψ w)*ψ w:=by dsimp[η];field_simp
      _= (‖ψ w‖:ℂ)*(‖ψ w‖:ℂ):=by
        rw[mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
        push_cast
        ring
  let H:ℂ→ℂ:=fun u=>1-η*ψ u
  have hH:DifferentiableOn ℂ H (ball z r):=(show DifferentiableOn ℂ (fun _ :ℂ=>(1:ℂ)) (ball z r) from differentiableOn_const _).sub (hD.const_mul η)
  have hPos:∀u∈ball z r,0<(H u).re:=by
    intro u hu
    have hR: (η*ψ u).re≤‖η*ψ u‖:=Complex.re_le_norm _
    rw[norm_mul,hη,one_mul] at hR
    have hN:=mem_ball_zero_iff.1 (hM hu)
    change 0<(1-η*ψ u).re
    simp only [sub_re,one_re]
    linarith
  have hFz:1-‖ψ z‖≤(H z).re:=by
    have hR:=Complex.re_le_norm (η*ψ z)
    rw[norm_mul,hη,one_mul] at hR
    change 1-‖ψ z‖≤(1-η*ψ z).re
    rw[sub_re,one_re]
    linarith
  have hFw:(H w).re=1-‖ψ w‖:=by simp[H,hηW,sub_re]
  have hB:‖w-z‖≤r/2:=by simpa[dist_eq_norm] using hw
  have hBound:=(re_bounds (hPos z hz) (hPos w hwB) (norm_nonneg _) (mem_ball_iff_norm.1 hwB)
    (schwarz_half hH hPos hwB)).2
  rw[hFw] at hBound
  have h1:(r/2)*(H z).re≤(r-‖w-z‖)*(H z).re:=
    mul_le_mul_of_nonneg_right (by linarith) (hPos z hz).le
  have h2:(r+‖w-z‖)*(1-‖ψ w‖)≤(3*r/2)*(1-‖ψ w‖):=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hwN.le)
  have hL:(r/2)*(1-‖ψ z‖)≤(3*r/2)*(1-‖ψ w‖):=
    (mul_le_mul_of_nonneg_left hFz (by positivity)).trans (h1.trans (hBound.trans h2))
  by_contra! hbad
  have hT:=mul_lt_mul_of_pos_left hbad (half_pos hr)
  nlinarith

/-- If a true connected compact region remains Euclidean-thick
inside a bounded conformal disk, its disk coordinates lie in a
uniform compact subdisk. The scale D and the domain may both vary. -/
theorem actual_uniform_disk_cap {δ C:ℝ}(hδ:0<δ)(hC:0<C):
    ∃r:ℝ,0<r∧r<1∧∀{D:ℝ},0<D→∀{U K:Set ℂ}{q:ℂ}{ψ:ℂ→ℂ},
      IsPreconnected K→q∈K→K⊆U→ψ q=0→
      DifferentiableOn ℂ ψ U→MapsTo ψ U (ball 0 1)→
      (∀z∈K,ball z (δ*D)⊆U)→
      (∀z∈K,dist z q≤C*D)→
      ∀z∈K,‖ψ z‖≤r:=by
  obtain ⟨N,hN⟩:=exists_nat_gt ((C+δ/4)^2/(δ/4)^2)
  have hNpos:0<N:=by
    have h:0<(N:ℝ):=(div_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hN
    exact_mod_cast h
  let r:ℝ:=1-(1/4:ℝ)^N
  have hp:0<(1/4:ℝ)^N:=by positivity
  have hr:0<r:=sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hNpos.ne')
  have hr1:r<1:=by dsimp[r];linarith
  refine ⟨r,hr,hr1,?_⟩
  intro D hD U K q ψ hK hq hKU hψq hψ hM hRoom hRad z hz
  by_contra! hBad
  let f:ℂ→ℝ:=fun w=>1-‖ψ w‖
  have hf1:f q=1:=by simp[f,hψq]
  have hfz:f z<(1/4:ℝ)^N:=by dsimp[f,r] at *;linarith
  have hfC:ContinuousOn f K:=continuousOn_const.sub ((hψ.continuousOn.mono hKU).norm)
  have hOrd:OrdConnected (f ''K):=(hK.image _ hfC).ordConnected
  have hFind:∀i:Fin N,∃w∈K,f w=(1/4:ℝ)^i.val:=by
    intro i
    have hL:(1/4:ℝ)^N≤(1/4:ℝ)^i.val:=
      Bound.pow_le_pow_right_of_le_one_or_one_le (Or.inr ⟨by norm_num,by norm_num,i.isLt.le⟩)
    have hR:(1/4:ℝ)^i.val≤1:=pow_le_one₀ (by norm_num) (by norm_num)
    exact hOrd.out (mem_image_of_mem f hz) ⟨q,hq,hf1⟩ ⟨hfz.le.trans hL,hR⟩
  choose x hx hX using hFind
  have hSep:∀i j:Fin N,i≠j→δ*D/2≤dist (x i) (x j):=by
    intro i j hij
    wlog hLT:i.val < j.val generalizing i j
    · have hGT:j.val < i.val:=by have hNe:i.val≠j.val:=fun he=>hij (Fin.ext he);omega
      simpa only [dist_comm (x j) (x i)] using this j i hij.symm hGT
    by_contra! hClose
    have hInv:dist (x j) (x i)≤δ*D/2:=by simpa only [dist_comm (x j) (x i)] using hClose.le
    have hLocal:=actual_disk_deficit_local (mul_pos hδ hD)
      (hψ.mono (hRoom _ (hx i))) (fun w hw=>hM (hRoom _ (hx i) hw)) hInv
    change f (x i)≤3*f (x j) at hLocal
    rw[hX,hX] at hLocal
    have hP:(1/4:ℝ)^j.val≤(1/4:ℝ)^(i.val+1):=
      Bound.pow_le_pow_right_of_le_one_or_one_le (Or.inr ⟨by norm_num,by norm_num,by omega⟩)
    rw[pow_succ] at hP
    have hpos:0<(1/4:ℝ)^i.val:=by positivity
    linarith
  have hPack:=actual_recovery_center_packing (p:=q) (s:=C*D) (r:=δ*D/4)
    (by positivity) (by positivity) x (fun i=>hRad _ (hx i))
    (fun i j hij=>by linarith[hSep i j hij])
  have hScale:(0:ℝ)<D^2:=sq_pos_of_pos hD
  have hNorm:(N:ℝ)*(δ/4)^2≤(C+δ/4)^2:=by
    by_contra! h
    have hM:=mul_lt_mul_of_pos_right h hScale
    nlinarith[hPack]
  have hContr: (C+δ/4)^2<(N:ℝ)*(δ/4)^2:=
    (div_lt_iff₀ (sq_pos_of_pos (by positivity:0<δ/4))).1 hN
  linarith

end GeneralMultibrot.ActualPrimitiveUniformDiskCap
