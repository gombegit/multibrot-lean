/- Genuine Proposition 9.5(b): a short geodesic in the marked center
cover pulls back to an admissible path after the exact full-return
and deck operations. All constants are degree/spacing uniform. -/
module
public import GeneralMultibrot.UnboundedActualHalfplaneMaps
public import GeneralMultibrot.UnboundedActualBasedFamilyArms
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real UpperHalfPlane ENNReal
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualArmHalfplane GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualAdmissiblePull
open GeneralMultibrot.UnboundedActualHalfplaneMaps GeneralMultibrot.UnboundedActualPartialArmShift
open GeneralMultibrot.UnboundedActualBasedFamilyArms
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.UnboundedShortenDiskAdapter
open GeneralMultibrot.UnboundedShorten
open GeneralMultibrot.UnboundedPuncturedHalfplaneArea (hol_ycay)
namespace GeneralMultibrot.UnboundedActualProp95b
set_option maxHeartbeats 3800000

lemma actual_full_arm_inverse {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c) {j:ℕ} (hj:j<n) {Q A:ℂ→ℂ}
    (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀y∈H,‖A y‖<1)
    (hAe:∀y∈H,Q (A y)=G.H j (exp (-y))) (hA0:A 0=0):
    ∃ R:ℂ→ℂ,DifferentiableOn ℂ R (ball 0 1)∧MapsTo R (ball 0 1) (ball 0 1)∧R 0=0∧
      (∀u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (R u))=Q u)∧
      ∀y∈H,R (A y)=A (y/(d:ℂ)):=by
  have h0:Q 0=G.H j 1:=by have hh:=hAe 0 wire_zero;simpa [hA0] using hh
  have hMod:(j+n)%n=j:=by rw [Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hj]
  have h0':Q 0=G.H ((j+n)%n) 1:=hMod.symm ▸ h0
  have hAe':∀y∈H,Q (A y)=G.H ((j+n)%n) (exp (-y)):=hMod.symm ▸ hAe
  obtain ⟨R,hRd,hRm,hR0,hRe,hRA,_⟩:=actual_partial_arm_inverse_shift hd hc G hj (le_refl n)
    hQ hQ h0 h0' hAc hAm hAe hA0 hAc hAm hAe' hA0
  rw [partialExponent_full hc.periodic.1 hj] at hRA
  exact ⟨R,hRd,hRm,hR0,hRe,hRA⟩

/-- All required return iterates, deck translations, and path
lengths are actual. The midpoint distance bound M may come from the
uniform satellite Frame theorem as M=log k+B_d. -/
theorem actual_prop95b_from_spacing {d:ℕ} (hd:2≤d) (C:ℝ) (hC:1≤C):
    ∃ B C₂:ℝ,0<B∧1≤C₂∧∀ n:ℕ,2≤n→∀ c:ℂ,∀ hc:IsCenter d c n,
      ∀ G:MarkedPhaseFamily d n c,
      (∀ j<n,∃ l<n,l≠j∧‖orbitPoint d c 0 l-orbitPoint d c 0 j‖≤C*‖deriv (G.H j) 0‖)→
      ∀ (j:ℕ),j<n→∀ Q A:ℂ→ℂ,
      Univ (centerMarks d c)ᶜ Q→ContinuousOn A H→(∀y∈H,‖A y‖<1)→
      (∀y∈H,Q (A y)=G.H j (exp (-y)))→A 0=0→
      ∀ M:ℝ,dd 0 (A (Real.log 2))≤M→∀ K R:ℝ,2≤K→∀ τ:ℕ,B*Real.log (2*K)≤τ→
      ∀ {α β θ:ℝ} {r:ℤ} {L L':ℝ→ℂ} {s:ℝ},
        End d hd c Q A α θ L→
        (d:ℝ)^τ*α=β+r→
        End d hd c Q A β ((d:ℝ)^(τ*n)*θ) L'→|β|≤1/2→
        PairLen d n c G Q A β L' (s-(τ*n:ℕ)) K→dd 0 (L' (s-(τ*n:ℕ)))≤R→
        PairPath d n c G Q A α L s (τ*Real.log d+(R+M+C₂)):=by
  letI:DynamicsDegree:=⟨d,hd⟩
  obtain ⟨H₀,a,hH₀,hGeo⟩:=actual_geodesic_heights hd C hC
  have hl2:=Real.log_pos one_lt_two
  let B:ℝ:=(Real.log (2*H₀)+a+1)/Real.log 2
  let C₂:ℝ:=1+π/Real.log 2
  refine ⟨B,C₂,by dsimp [B];have hL:0<Real.log (2*H₀):=Real.log_pos (by linarith);positivity,by dsimp [C₂];linarith [div_pos Real.pi_pos hl2],?_⟩
  intro n hn c hc G hSep j hj Q A hQ hAc hAm hAe hA0 M hM K R hK τ hτ α β θ r L L' s hL hAng hL' hβ hLen hDist
  have hd0:0<d:=by omega
  have hdR:0<(d:ℝ):=by positivity
  have hDN:0<(d:ℝ)^τ:=by positivity
  have hlK:1≤Real.log (2*K):=by rw [Real.le_log_iff_exp_le (by linarith)];linarith [Real.exp_one_lt_d9]
  have hτN:2*(H₀*(2*K)^a)≤(d:ℝ)^τ:=by
    have h1:(Real.log (2*H₀)+a+1)*Real.log (2*K)≤τ*Real.log 2:=by
      dsimp [B] at hτ
      rw [div_mul_eq_mul_div,div_le_iff₀ hl2] at hτ
      exact hτ
    have h2:2*(H₀*(2*K)^a)=Real.exp (Real.log (2*H₀)+a*Real.log (2*K)):=by
      rw [Real.exp_add,Real.exp_log (by positivity),Real.exp_nat_mul,Real.exp_log (by linarith)];ring
    have h3:(2:ℝ)^τ=Real.exp (τ*Real.log 2):=by rw [Real.exp_nat_mul,Real.exp_log two_pos]
    have h4:2*(H₀*(2*K)^a)≤(2:ℝ)^τ:=by
      rw [h2,h3,Real.exp_le_exp]
      nlinarith [Real.log_nonneg (show 1≤2*H₀ by linarith)]
    exact h4.trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _)
  obtain ⟨J,hJd,hJm,hJ0,hJe,hJA⟩:=actual_full_arm_inverse hd hc G hj hQ hAc hAm hAe hA0
  obtain ⟨T,hTd,hTm,hTe,hTi,hTA,hRet⟩:=actual_pair_end_return hd hc G hj hQ hAc hAm hAe hJd hJm hJe hJA τ r hAng hL hL'
  obtain ⟨hIt,hArm⟩:=actual_return_iterate hd hJm hAm hJe hJA τ
  let t:ℝ:=s-(τ*n:ℕ)
  let x:=toHp (A ((Real.log 2:ℂ)+angleLog β))
  let y:=toHp (L' t)
  have hAx:‖A ((Real.log 2:ℂ)+angleLog β)‖<1:=hAm _ (arm_start_H β _ (Real.log_nonneg one_le_two))
  have hAy:‖L' t‖<1:=mem_ball1.1 (hL'.lift t).1
  have hX:ycay UpperHalfPlane.I x=A ((Real.log 2:ℂ)+angleLog β):=toHp_ycay _ hAx
  have hY:ycay UpperHalfPlane.I y=L' t:=toHp_ycay _ hAy
  obtain ⟨γ,hγlen,hγadm⟩:=hLen (2*K) (by linarith)
  obtain ⟨ζ,hζlen,hζgeo⟩:=exists_geodesic x y
  let U:ℂ→ℂ:=J^[τ] ∘ T
  have hUm:MapsTo U (ball (0:ℂ) 1) (ball 0 1):=(hJm.iterate τ).comp hTm
  have hUd:DifferentiableOn ℂ U (ball 0 1):=(hJd.iterate hJm τ).comp hTd hTm
  have hUE:∀u∈ball (0:ℂ) 1,(criticalIter d c)^[τ*n] (Q (U u))=Q u:=fun u hu=>by
    dsimp [U];rw [hIt _ (hTm hu),hTe _ (mem_ball1.1 hu)]
  let q:ℍ→ℂ:=fun z=>Q (ycay UpperHalfPlane.I z)
  have hq:Hol q:=hol_ycay hQ.diff UpperHalfPlane.I
  have hqAvoid:∀v j,j<n→q v≠orbitPoint d c 0 j:=fun v j hj=>by
    intro he
    exact hQ.maps (mem_ball1.2 (norm_ycay_lt UpperHalfPlane.I v)) ⟨j,he.symm⟩
  have hUgeo:∀v:ℍ,dist x v+dist v y≤dist x y→PhysicalAdmissible d n c G (q (hpLift U v)):=by
    intro v hv
    obtain ⟨hG,hMod⟩:=hGeo n hn c hc G hSep q hq hqAvoid γ (2*K) (by linarith) hγlen hγadm v hv
    apply actual_adm_pull hd hc G hτN (z':=q v) ?_ hG hMod
    dsimp [q];rw [hpLift_ycay hUm];exact hUE _ (mem_ball1.2 (norm_ycay_lt _ _))
  let h₀:=Real.log 2/(2*π)
  let h₁:=h₀/(d:ℝ)^τ
  have hh₀:0<h₀:=armMidHeight_pos
  have hh₁:0<h₁:=div_pos hh₀ hDN
  have hh₁le:h₁≤h₀:=div_le_self hh₀.le (one_le_pow₀ (show (1:ℝ)≤d by exact_mod_cast (show 1≤d by omega)))
  have hArmD:=actual_based_arm_hol G hj.le hQ hAc hAm hAe
  have he₀:hpArm A (pt α h₀)=toHp (A ((Real.log 2:ℂ)+angleLog α)):=hpArm_start A α
  have he₁:hpArm A (pt α h₁)=hpLift U x:=by
    unfold hpArm hpLift
    rw [logHp_pt _ _ hh₁,hX]
    congr 1
    dsimp [U]
    have hY:((Real.log 2:ℂ)+angleLog β)∈H:=arm_start_H β _ (Real.log_nonneg one_le_two)
    rw [hTA _ hY,hArm _ (by change 0≤(((Real.log 2:ℂ)+angleLog β)+angleLog r).re;rw [add_re,add_re,ofReal_re,angleLog_re,angleLog_re,add_zero,add_zero];exact Real.log_nonneg one_le_two)]
    congr 1
    have hEq1:angleLog β+angleLog (r:ℝ)=((d^τ:ℕ):ℂ)*angleLog α:=by
      rw [←angleLog_add,←hAng]
      simpa only [Nat.cast_pow] using angleLog_nat_mul (d^τ) α
    rw [add_assoc,hEq1]
    have hEq2:2*π*h₁=Real.log 2/(d:ℝ)^τ:=by dsimp [h₁,h₀];field_simp
    rw [hEq2]
    push_cast
    field_simp [pow_ne_zero τ (show (d:ℂ)≠0 by exact_mod_cast hd0.ne')]
  have he₂:toHp (L s)=hpLift U y:=by
    unfold hpLift
    rw [hY]
    congr 1
    dsimp [U,t]
    have hh:=hRet (s-(τ*n:ℕ))
    rwa [sub_add_cancel] at hh
  obtain ⟨κ,hκlen,hκgeom⟩:=exists_vertical α hh₀ hh₁
  let κ':Path (toHp (A ((Real.log 2:ℂ)+angleLog α))) (hpLift U x):=
    (κ.map (hpArm_cont hArmD hAm)).cast he₀.symm he₁.symm
  let ζ':Path (hpLift U x) (toHp (L s)):=
    (ζ.map (hpLift_cont hUd hUm)).cast rfl he₂
  have hκ':∀u,κ' u=hpArm A (κ u):=fun _=>rfl
  have hζ':∀u,ζ' u=hpLift U (ζ u):=fun _=>rfl
  have hκadm:∀u,PhysicalAdmissible d n c G (q (κ' u)):=by
    intro u
    rw [hκ']
    dsimp [q]
    rw [hpArm_ycay hAm,hAe _ (logHp_H (κ u).im_pos)]
    apply actual_adm_radius hd hc G hj
    · rw [norm_exp,neg_re,Real.exp_lt_one_iff,logHp_re]
      change -(2*π*(κ u).im)<0
      exact neg_lt_zero.mpr (by positivity)
    · rw [norm_exp,neg_re,logHp_re]
      have hh: (κ u).im≤h₀:=(hκgeom u).2.2.trans (max_eq_left hh₁le).le
      have hh':2*π*(κ u).im≤Real.log 2:=by
        have hi:2*π*h₀=Real.log 2:=by dsimp [h₀];field_simp
        nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤2*π by positivity)]
      calc (1:ℝ)/2=Real.exp (-Real.log 2):=by rw [Real.exp_neg,Real.exp_log two_pos,one_div]
        _≤_:=Real.exp_le_exp.2 (by change -Real.log 2≤-(2*π*(κ u).im);linarith)
  have hζadm:∀u,PhysicalAdmissible d n c G (q (ζ' u)):=fun u=>by rw [hζ'];exact hUgeo _ (hζgeo u)
  have hκcost:|Real.log h₀-Real.log h₁|=(τ:ℝ)*Real.log d:=by
    dsimp [h₁]
    rw [Real.log_div hh₀.ne' hDN.ne',Real.log_pow,sub_sub_cancel,abs_of_nonneg (by positivity)]
  have hdist:dist x y≤R+M+C₂:=by
    rw [dd_toHp hAx hAy]
    have hAmid:‖A (Real.log 2)‖<1:=hAm _ (by change 0≤((Real.log 2:ℝ):ℂ).re;rw [ofReal_re];exact Real.log_nonneg one_le_two)
    have hHorizontal:=dd_arm_horizontal hArmD hAm 0 β
    rw [show angleLog 0=0 by simp [angleLog],add_zero,zero_sub,abs_neg] at hHorizontal
    have hT1:=dd_tri (a:=0) (b:=A (Real.log 2)) (c:=A ((Real.log 2:ℂ)+angleLog β)) (by simp) hAmid hAx
    have hT2:=dd_tri (a:=A ((Real.log 2:ℂ)+angleLog β)) (b:=0) (c:=L' t) hAx (by simp) hAy
    rw [dd_comm _ 0] at hT2
    dsimp [C₂,t] at *
    have hh:=mul_le_mul_of_nonneg_left hβ (show 0≤2*π/Real.log 2 by positivity)
    have hh':(2*π/Real.log 2)*(1/2)=π/Real.log 2:=by ring
    rw [hh'] at hh
    linarith
  refine ⟨κ'.trans ζ',?_,?_⟩
  · have hV1:eVariationOn κ' univ≤ENNReal.ofReal ((τ:ℝ)*Real.log d):=by
      have hh:(κ':unitInterval→ℍ)=hpArm A ∘ κ:=funext hκ'
      rw [hh]
      exact (var_map (hpArm_dist_le hArmD hAm) κ).trans (by rwa [hκcost] at hκlen)
    have hV2:eVariationOn ζ' univ≤ENNReal.ofReal (R+M+C₂):=by
      have hh:(ζ':unitInterval→ℍ)=hpLift U ∘ ζ:=funext hζ'
      rw [hh]
      exact (var_map (hpLift_dist_le hUd hUm) ζ).trans (hζlen.trans (ENNReal.ofReal_le_ofReal hdist))
    refine (var_trans κ' ζ').trans ?_
    rw [ENNReal.ofReal_add (by positivity) (dist_nonneg.trans hdist)]
    exact add_le_add hV1 hV2
  · intro u
    have hMem:(κ'.trans ζ') u∈range (κ'.trans ζ'):=⟨u,rfl⟩
    rw [Path.trans_range] at hMem
    rcases hMem with ⟨v,hv⟩|⟨v,hv⟩
    · rw [←hv];exact hκadm v
    · rw [←hv];exact hζadm v

end GeneralMultibrot.UnboundedActualProp95b
