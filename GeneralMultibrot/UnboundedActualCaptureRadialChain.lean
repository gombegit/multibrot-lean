/- Actual radial multiplier chain through the all-co-root capture
region, with genuine open half-step times and logarithmic count.
Port of the source Transport §13, using its checked radial grid. -/
module
public import GeneralMultibrot.ActualContainRadialSteps
public import GeneralMultibrot.UnboundedMovingActualPi
@[expose] public section
noncomputable section
open Set Metric Filter Topology Function Complex
open GeneralMultibrot.ActualContainRadialSteps GeneralMultibrot.UnboundedMovingActualPi
namespace GeneralMultibrot.UnboundedActualCaptureRadialChain
set_option maxHeartbeats 1400000

/-- A small relative move from the radius to the genuine attachment
stays separated from every inactive/active conformal root. -/
lemma perturb_mem {m:ℕ}(hm:0<m){η:ℂ}(hη:‖η‖=1){a δ r:ℝ}{w:ℂ}
    (hδ:0<δ)(hδ1:δ≤1)(hsep:∀u:ℂ,u^m=1 → δ≤‖η-u‖)(hr:0≤r)(hr1:r<1)
    (hw:‖w-(r:ℂ)*η‖≤(1-r)/4):w∈Pi m a η δ:=by
  have hN:‖(r:ℂ)*η‖=r:=by rw [norm_mul,norm_real,Real.norm_of_nonneg hr,hη,mul_one]
  have hwN:‖w‖≤r+(1-r)/4:=by
    have h:=norm_add_le (w-(r:ℂ)*η) ((r:ℂ)*η)
    rw [sub_add_cancel,hN] at h
    linarith
  left
  refine ⟨by linarith,?_⟩
  intro u hu
  have huN:=Complex.norm_eq_one_of_pow_eq_one hu hm.ne'
  by_cases h:δ/2≤1-r
  · have ht:=norm_sub_norm_le u w
    rw [huN,norm_sub_rev] at ht
    linarith
  · have hD:‖η-(r:ℂ)*η‖=1-r:=by
      rw [show η-(r:ℂ)*η=((1-r:ℝ):ℂ)*η by push_cast;ring,norm_mul,norm_real,Real.norm_of_nonneg (by linarith),hη,mul_one]
    have h1:=norm_sub_le η ((r:ℂ)*η)
    have h2:=norm_sub_le (w-(r:ℂ)*η) (u-(r:ℂ)*η)
    have h3:=norm_add_le (η-(r:ℂ)*η) ((r:ℂ)*η-w)
    rw [show η-(r:ℂ)*η+((r:ℂ)*η-w)=η-w by ring,hD,norm_sub_rev ((r:ℂ)*η) w] at h3
    have h4:=norm_add_le (η-w) (w-u)
    rw [sub_add_sub_cancel] at h4
    linarith [hsep u hu]

def rr (ρ ε:ℝ)(j:ℕ):ℝ:=grid (ρ/2) ε j

def rStep (η:ℂ)(ρ ε:ℝ)(j:ℕ)(s:ℂ):ℂ:=(rr ρ ε j:ℂ)*η+((ρ*(1-rr ρ ε j)/2:ℝ):ℂ)*s

def rTime (η:ℂ)(ρ ε:ℝ)(j:ℕ):ℂ:=(((rr ρ ε (j+1)-rr ρ ε j)/(ρ*(1-rr ρ ε j)/2):ℝ):ℂ)*η

def lastWide (η:ℂ)(ε:ℝ)(s:ℂ):ℂ:=((1-ε/16:ℝ):ℂ)*η+((ε/2:ℝ):ℂ)*s

lemma lastWide_eq {η:ℂ}{ε:ℝ}{s:ℂ}:lastWide η ε s=last η ε (2*s):=by unfold lastWide last;push_cast;ring

def step (η:ℂ)(rs ρ ε:ℝ)(M i:ℕ):ℂ → ℂ:=
  if i=0 then fun s=>(rs:ℂ)*s else if i≤M then rStep η ρ ε (i-1) else lastWide η ε

def timeAt (η:ℂ)(rs ρ ε:ℝ)(M i:ℕ):ℂ:=
  if i=0 then ((ρ/2/rs:ℝ):ℂ)*η else if i≤M then rTime η ρ ε (i-1) else 0

/-- Actual full and half disks and the exact common endpoints.
The number of steps is uniform logarithmic, while all half disks
remain in Π and all whole disks avoid 0 except the first. -/
theorem actual_radial_chain {m:ℕ}(hm:0<m){η:ℂ}(hη:‖η‖=1){a δ ε rs ρ:ℝ}
    (ha:0<a)(hδ:0<δ)(hδ1:δ≤1)(hsep:∀u:ℂ,u^m=1 → δ≤‖η-u‖)
    (hε:0<ε)(hε1:ε≤1)(hεa:ε≤a*δ^2)(hrs:0<rs)(hrs1:rs≤1/2)(hρ:0<ρ)(hρrs:ρ≤rs/4):
    ∃M:ℕ,(M:ℝ)≤1+(8/ρ)*Real.log (16/ε)∧
      (∀i,AnalyticOnNhd ℂ (step η rs ρ ε M i) (ball 0 1))∧
      (∀i s,s∈ball (0:ℂ) 1 → step η rs ρ ε M i s∈ball (0:ℂ) 1∪ball η ε)∧
      (∀i,i≠0 → ∀s∈ball (0:ℂ) 1,step η rs ρ ε M i s≠0)∧
      (∀i s,s∈ball (0:ℂ) (1/2) → step η rs ρ ε M i s∈Pi m a η δ)∧
      (∀i,timeAt η rs ρ ε M i∈ball (0:ℂ) (1/2))∧
      (∀i,i<M+1 → step η rs ρ ε M i (timeAt η rs ρ ε M i)=step η rs ρ ε M (i+1) 0)∧
      step η rs ρ ε M 0=(fun s=>(rs:ℂ)*s)∧
      step η rs ρ ε M (M+1)=lastWide η ε:=by
  have hρ1:ρ≤1/8:=by linarith
  obtain ⟨M,hM,hCost⟩:=grid_count (ρ:=ρ/2) (by positivity) (by linarith) hε hε1
  have hCost':(M:ℝ)≤1+(8/ρ)*Real.log (16/ε):=by convert hCost using 1 <;> ring
  have hr0:rr ρ ε 0=ρ/2:=grid_zero (by linarith) hε1
  have hrr:∀j,ρ/2≤rr ρ ε j∧rr ρ ε j<1:=fun j=>⟨grid_ge (by positivity) (by linarith) hε1 j,grid_lt hε j⟩
  have hM':rr ρ ε M=1-ε/16:=hM
  have hRad:∀j s,s∈ball (0:ℂ) 1 → rStep η ρ ε j s∈ball (0:ℂ) 1∧rStep η ρ ε j s≠0∧rStep η ρ ε j s∈Pi m a η δ:=by
    intro j s hs
    let r:=rr ρ ε j
    have hR:0<ρ*(1-r)/2:=div_pos (mul_pos hρ (sub_pos.2 (hrr j).2)) (by norm_num)
    have hd:‖rStep η ρ ε j s-(r:ℂ)*η‖<(ρ*(1-r)/2):=by
      rw [rStep,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hs)
    have hN:‖(r:ℂ)*η‖=r:=by rw [norm_mul,norm_real,Real.norm_of_nonneg (by have h:=hrr j;dsimp [r];linarith),hη,mul_one]
    have hr:=hrr j
    have hv:=norm_sub_norm_le (rStep η ρ ε j s) ((r:ℂ)*η)
    rw [hN] at hv
    have hv':=norm_sub_norm_le ((r:ℂ)*η) (rStep η ρ ε j s)
    rw [hN,norm_sub_rev] at hv'
    refine ⟨mem_ball_zero_iff.2 (by nlinarith [mul_pos (show 0<1-r by exact sub_pos.2 hr.2) (show 0<1-ρ/2 by linarith)]),?_,?_⟩
    · intro h0
      rw [h0,zero_sub,norm_neg,hN] at hd
      nlinarith [show 0≤r by linarith [hr.1],mul_nonneg hρ.le (show 0≤r by linarith [hr.1])]
    · exact perturb_mem hm hη hδ hδ1 hsep (by linarith [hr.1]) hr.2
        (hd.le.trans (by nlinarith [mul_nonneg (show 0≤1-r by linarith [hr.2]) (show 0≤1/4-ρ/2 by linarith)]))
  have hLast:∀s∈ball (0:ℂ) 1,lastWide η ε s∈ball η ε∧lastWide η ε s≠0:=by
    intro s hs
    have hA:‖((1-ε/16:ℝ):ℂ)*η‖=1-ε/16:=by rw [norm_mul,norm_real,Real.norm_of_nonneg (by linarith),hη,mul_one]
    have hB:‖((ε/2:ℝ):ℂ)*s‖<ε/2:=by rw [norm_mul,norm_real,Real.norm_of_nonneg (by positivity)];exact mul_lt_of_lt_one_right (by positivity) (mem_ball_zero_iff.1 hs)
    refine ⟨?_,?_⟩
    · apply mem_ball_iff_norm.2
      rw [lastWide,show ((1-ε/16:ℝ):ℂ)*η+((ε/2:ℝ):ℂ)*s-η=((-ε/16:ℝ):ℂ)*η+((ε/2:ℝ):ℂ)*s by push_cast;ring]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul,norm_real,Real.norm_of_nonpos (by linarith),hη,mul_one]
      linarith
    · intro h
      have hC:=congrArg norm (eq_neg_of_add_eq_zero_left (show _+_=0 from h))
      rw [norm_neg,hA] at hC
      linarith
  refine ⟨M,hCost',?_,?_,?_,?_,?_,?_,by simp [step],by simp [step]⟩
  · intro i
    unfold step
    split_ifs <;> first | fun_prop | (unfold rStep;fun_prop) | (unfold lastWide;fun_prop)
  · intro i s hs
    unfold step
    split_ifs
    · left
      rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hrs.le]
      exact (mul_lt_of_lt_one_right hrs (mem_ball_zero_iff.1 hs)).trans_le (by linarith)
    · exact Or.inl (hRad _ _ hs).1
    · exact Or.inr (hLast s hs).1
  · intro i hi s hs
    unfold step
    split_ifs
    · contradiction
    · exact (hRad _ _ hs).2.1
    · exact (hLast s hs).2
  · intro i s hs
    have hs':s∈ball (0:ℂ) 1:=ball_subset_ball (by norm_num) hs
    unfold step
    split_ifs
    · left
      have hN:‖(rs:ℂ)*s‖<1/4:=by
        rw [norm_mul,norm_real,Real.norm_of_nonneg hrs.le]
        calc _<rs*(1/2):=mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hs) hrs
             _≤1/4:=by linarith
      refine ⟨by linarith,fun u hu=>?_⟩
      have h:=norm_sub_norm_le u ((rs:ℂ)*s)
      rw [Complex.norm_eq_one_of_pow_eq_one hu hm.ne',norm_sub_rev] at h
      linarith
    · exact (hRad _ _ hs').2.2
    · right
      exact ball_subset_ball hεa (hLast s hs').1
  · intro i
    unfold timeAt
    split_ifs
    · rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg (by positivity),hη,mul_one,div_lt_iff₀ hrs]
      linarith
    · let j:=i-1
      have hr:rr ρ ε j<1:=(hrr j).2
      have hR:0<ρ*(1-rr ρ ε j)/2:=by positivity
      have hMono:rr ρ ε j≤rr ρ ε (j+1):=grid_mono (by positivity) (by linarith) j
      have hSt:=grid_step (ρ:=ρ/2) (by positivity) (by linarith) hε j
      rw [mem_ball_zero_iff]
      change ‖rTime η ρ ε j‖<1/2
      rw [rTime,norm_mul,norm_real,Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hMono) hR.le),hη,mul_one,div_lt_iff₀ hR]
      change rr ρ ε (j+1)-rr ρ ε j≤(ρ/2)*(1-rr ρ ε j)/4 at hSt
      linarith
    · exact mem_ball_self (by norm_num)
  · intro i hi
    by_cases hi0:i=0
    · subst i
      have h0:step η rs ρ ε M 0 (timeAt η rs ρ ε M 0)=(↑(ρ/2):ℂ)*η:=by
        simp only [step,timeAt,ite_true];push_cast
        field_simp [show (rs:ℂ)≠0 by exact_mod_cast hrs.ne']
      rw [h0]
      by_cases hm1:1≤M
      · simp [step,hm1,rStep,hr0]
      · have hM0:M=0:=by omega
        subst M
        have hEq:=hr0.symm.trans hM'
        simp [step,lastWide,hEq]
    · have hiM:i≤M:=by omega
      have hj:i-1+1=i:=by omega
      have hR:0<ρ*(1-rr ρ ε (i-1))/2:=by have h:=(hrr (i-1)).2;positivity
      simp only [step,timeAt,if_neg hi0,if_pos hiM,rStep,rTime]
      rw [←mul_assoc (↑(ρ*(1-rr ρ ε (i-1))/2):ℂ),←Complex.ofReal_mul,mul_div_cancel₀ _ hR.ne',←add_mul,←Complex.ofReal_add]
      have hEq:(rr ρ ε (i-1)+ (rr ρ ε (i-1+1)-rr ρ ε (i-1)))=rr ρ ε i:=by rw [hj];ring
      rw [hEq]
      by_cases hiM':i+1≤M
      · simp [show i+1≠0 by omega,hiM',rStep]
      · have he:i=M:=by omega
        subst i
        simp [show M+1≠0 by omega,hiM',lastWide,hM']
end GeneralMultibrot.UnboundedActualCaptureRadialChain
