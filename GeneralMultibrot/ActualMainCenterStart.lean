/- Actual zero-center start, independent of the external phase,
potential h≤1, d≥2 and parent period one normalization.
This gives the uniform base of the satellite-chain induction. -/
module
public import GeneralMultibrot.ActualRootRayLogHeight
public import GeneralMultibrot.ActualHyperbolicStageBFixed
public import GeneralMultibrot.ActualWakeExcludesOrigin
public import GeneralMultibrot.ActualBasinRadialInvariant
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real unitInterval
open GeneralMultibrot.ActualWakeExcludesOrigin GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualLogRayDepth
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2300000

lemma actual_zero_filled_disk {d:ℕ}(hd:2≤d):filledJuliaSet d 0=closedBall (0:ℂ) 1:=by
  ext z
  rw [mem_closedBall_zero_iff]
  constructor
  · intro hz
    have h:=greenPotential_zero_of_mem_filled hd hz
    rw [greenPotential_zero_parameter hd,logPlus] at h
    by_contra! hN
    rw [max_eq_right hN.le] at h
    exact (Real.log_pos hN).ne' h
  · intro hz
    by_contra hn
    have h:=greenPotential_pos_of_not_mem_filled hd hn
    rw [greenPotential_zero_parameter hd,logPlus,max_eq_left hz,Real.log_one] at h
    linarith
lemma actual_zero_fatou_disk {d:ℕ}(hd:2≤d):fatouComponent d 0 0=ball (0:ℂ) 1:=by
  unfold fatouComponent
  rw [actual_zero_filled_disk hd,interior_closedBall _ (by norm_num:(1:ℝ)≠0)]
  exact subset_antisymm (connectedComponentIn_subset _ _) ((convex_ball (0:ℂ) 1).isPreconnected.subset_connectedComponentIn (mem_ball_self one_pos) subset_rfl)

lemma actual_zero_cycle_marks (d:ℕ):cycleMarkSet d 0 0 1={0}:=by
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    have h:j.1=0:=by have:=j.isLt;omega
    simp [orbitPoint,h]
  · intro h
    have he:z=0:=by simpa using h
    subst z
    exact ⟨⟨0,by omega⟩,rfl⟩

theorem actual_zero_center_start {d:ℕ}(hd:2≤d)
    (B:ClosedBasinDisc (fatouComponent d 0 0) 0) {v:ℂ}(hv:‖v‖=1)
    {h:ℝ}(hh:0<h)(hh1:h≤1):
    ∃ u:ℂ,∃ hu:‖u‖=1,∃ R:Path (B.Ψ u) ((Real.exp h:ℂ)*v),
      (∀ t:unitInterval,0<t→R t=logRay d hd 0 (actualRayLog v (h*t)))∧
      (∀ t,R t∉cycleMarkSet d 0 0 1)∧
      Short (cycleMarkSet d 0 0 1)ᶜ (ed (cycleMarkSet d 0 0 1))
        ((B.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R) 12:=by
  have hB:BijOn B.Ψ (ball 0 1) (ball 0 1):=by
    have hb:=B.ψbij.congr B.eqOpen.symm
    have hU:=actual_zero_fatou_disk hd
    exact ⟨fun z hz=>hU ▸ hb.mapsTo hz,hb.injOn,fun z hz=>hb.surjOn (hU.symm ▸ hz)⟩
  have hB0:B.Ψ 0=0:=(B.eqOpen (mem_ball_self one_pos)).trans B.ψ0
  have hId:JordanChart (fun z:ℂ=>z):=⟨continuousOn_id,fun _ _ _ _ h=>h,differentiableOn_id⟩
  obtain ⟨ω,hω,hEq⟩:=actual_closed_chart_rotation B.jordan hId hB (bijOn_id _) (by simpa using hB0)
  let u:=ω⁻¹*v
  have hu:‖u‖=1:=by simp [u,norm_mul,norm_inv,hω,hv]
  have hω0:ω≠0:=norm_ne_zero_iff.1 (by simpa [hω])
  have hw:ω*u=v:=by dsimp [u];rw [←mul_assoc,mul_inv_cancel₀ hω0,one_mul]
  have hbu:B.Ψ u=v:=(hEq u (mem_closedBall_zero_iff.2 hu.le)).trans hw
  let R:Path (B.Ψ u) ((Real.exp h:ℂ)*v):=
    ⟨⟨fun t:unitInterval=>(Real.exp (h*t):ℂ)*v,by fun_prop⟩,by simp [hbu],by simp⟩
  have hRv(t:unitInterval):R t=(Real.exp (h*t):ℂ)*v:=rfl
  have hRlog(t:unitInterval)(ht:0<t):R t=logRay d hd 0 (actualRayLog v (h*t)):=by
    rw [hRv,logRay,actualRayLog_exp hv,globalChi_zero_parameter hd]
    rw [norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,hv,mul_one]
    exact Real.one_lt_exp_iff.2 (mul_pos hh ht)
  refine ⟨u,hu,R,hRlog,?_,?_⟩
  · intro t
    rw [actual_zero_cycle_marks,hRv]
    exact fun he=>mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (norm_ne_zero_iff.1 (by simpa [hv])) (mem_singleton_iff.1 he)
  · let β:=((B.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R)
    have hβ:∀ t:unitInterval,∃ r∈Icc (1/2:ℝ) 3,β t=(r:ℂ)*v:=by
      intro t
      dsimp [β] at *
      simp only [Path.trans_apply]
      split_ifs with ht
      · rw [JordanChart.rad]
        let t':unitInterval:=⟨2*(t:ℝ),by constructor <;> linarith [t.2.1,t.2.2]⟩
        have htB:rd (1/2) u t'∈closedBall (0:ℂ) 1:=rd_mem (by norm_num) (by norm_num) hu t'
        refine ⟨1/2+(1-1/2)*(t':ℝ),⟨by linarith [t'.2.1],by linarith [t'.2.2]⟩,?_⟩
        change B.Ψ (rd (1/2) u t')=_
        rw [hEq _ htB]
        change ω*(((1/2+(1-1/2)*(t':ℝ):ℝ):ℂ)*u)=_
        rw [←mul_assoc,mul_comm ω _,mul_assoc,hw]
      · let t':unitInterval:=⟨2*(t:ℝ)-1,by constructor <;> linarith [t.2.1,t.2.2]⟩
        refine ⟨Real.exp (h*t'),⟨?_,?_⟩,rfl⟩
        · have he:1≤Real.exp (h*(t':ℝ)):=Real.one_le_exp_iff.2 (mul_nonneg hh.le t'.2.1)
          linarith
        · have he:Real.exp (h*(t':ℝ))≤Real.exp 1:=Real.exp_le_exp.2 (by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr t'.2.2)])
          linarith [Real.exp_one_lt_d9]
    have hBall:∀ t:unitInterval,β t∈ball ((7/4:ℂ)*v) (3/2:ℝ):=by
      intro t
      obtain ⟨r,hr,he⟩:=hβ t
      rw [he,mem_ball,dist_eq_norm,←sub_mul,norm_mul,hv,mul_one,show (7/4:ℂ)=((7/4:ℝ):ℂ) by norm_num,←ofReal_sub,norm_real,Real.norm_eq_abs]
      exact abs_lt.2 ⟨by linarith [hr.1],by linarith [hr.2]⟩
    rw [actual_zero_cycle_marks]
    have hρ:∀ z∈ball ((7/4:ℂ)*v) (3/2:ℝ),ed ({0}:Set ℂ) z≤4:=by
      intro z hz
      have hnorm:1/4<‖z‖:=by
        have h:=norm_sub_norm_le ((7/4:ℂ)*v) z
        have hn:‖(7/4:ℂ)*v‖=7/4:=by rw [norm_mul,hv,mul_one];norm_num
        rw [hn,norm_sub_rev] at h
        rw [mem_ball,dist_eq_norm] at hz
        linarith
      rw [ed,infDist_singleton,dist_zero_right]
      exact (inv_le_comm₀ (by linarith) (by norm_num:0<(4:ℝ))).2 (by linarith)
    have hU:ball ((7/4:ℂ)*v) (3/2:ℝ)⊆({0}:Set ℂ)ᶜ:=by
      intro z hz he
      rw [mem_singleton_iff.1 he,mem_ball,dist_zero_left,norm_mul,hv,mul_one] at hz
      norm_num at hz
    let times:ℕ→ℝ:=fun j=>j
    have ht:Monotone times:=fun j k h=>by dsimp [times];exact_mod_cast h
    have hs:∀ i<(1:ℕ),∀ s∈Icc (times i) (times (i+1)),β.extend s∈ball ((7/4:ℂ)*v) (3/2:ℝ):=by
      intro i hi s hs
      have hi0:i=0:=by omega
      subst i
      have hs':s∈Icc (0:ℝ) 1:=by simpa [times] using hs
      rw [Path.extend_apply _ hs']
      exact hBall ⟨s,hs'⟩
    have hS:=short_of_balls (U:=({0}:Set ℂ)ᶜ) (ρ:=ed {0}) β (t:=times) (N:=1) ht (by simp [times]) (by simp [times])
      (c:=fun _=>(7/4:ℂ)*v) (r:=fun _=>3/2) (M:=6) (by norm_num) (fun i hi=>hU)
      (fun i hi z hz=>by norm_num;exact hρ z hz) hs
    norm_num at hS
    exact hS
end GeneralMultibrot.ActualMotionQuasisymmetry
