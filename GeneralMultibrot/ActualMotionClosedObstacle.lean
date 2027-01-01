/- Actual holomorphic-motion relative path transfer holds for every
closed nonempty obstacle set, not only finitely many punctures. This
permits use of the true Fatou boundary in the internal radius control. -/
module
public import GeneralMultibrot.ActualMotionRelativePassage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1600000
theorem actual_motion_subdivided_passage_closed :
    ∃ δ:ℝ,0<δ∧δ≤1∧∀ (M:GeneralMultibrot.Slod.Motion)
      (E:Set ℂ),IsClosed E→E.Nonempty→∀ s:ℂ,‖s‖≤1/2→
      ∀ Q:ℂ→ℂ,Univ (M.H s '' E)ᶜ Q→
      ∀ c:ℕ→unitInterval→ℂ,(∀ i,Continuous (c i))→
      (∀ i,c i 0∉E)→(∀ i,c i 1=c (i+1) 0)→
      (∀ i t,‖c i t-c i 0‖≤δ*infDist (c i 0) E)→
      ∀ v:ℂ,‖v‖<1→Q v=M.H s (c 0 0)→
      ∃ x:ℕ→ℂ,∃ l:ℕ→unitInterval→ℂ,
      x 0=v∧(∀ i,‖x i‖<1∧Q (x i)=M.H s (c i 0))∧
      (∀ i,Continuous (l i)∧l i 0=x i∧l i 1=x (i+1)∧
        (∀ t,‖l i t‖<1∧Q (l i t)=M.H s (c i t)))∧
      ∀ k:ℕ,dd v (x k)≤(k:ℝ)*Real.log 3 := by
  obtain ⟨δ,hδ,hδ1,hRel⟩:=actual_motion_relative_ball
  refine ⟨δ,hδ,hδ1,?_⟩
  intro M E hE hEn s hs Q hQ c hc hc0 hjoin hsmall v hv hve
  let W:=M.H s '' E
  have hWc:IsClosed W:=(M.H s).isClosedMap _ hE
  have hWne:W.Nonempty:=hEn.image _
  let a:=fun i=>M.H s (c i 0)
  have ha:∀ i,a i∉W:=by
    intro i he
    obtain ⟨b,hb,hbe⟩:=he
    exact hc0 i ((M.H s).injective hbe.symm ▸ hb)
  let V:=fun i:ℕ=>{z:ℂ // ‖z‖<1∧Q z=a i}
  have hNext:∀ i:ℕ,∀ v:V i,∃ w:V (i+1),∃ l:unitInterval→ℂ,
      Continuous l∧l 0=v.val∧l 1=w.val∧
      (∀ t,‖l t‖<1∧Q (l t)=M.H s (c i t))∧dd v.val w.val≤Real.log 3:=by
    intro i v
    let r:=infDist (a i) W
    have hr:0<r:=(hWc.notMem_iff_infDist_pos hWne).1 (ha i)
    have hBall:ball (a i) r⊆Wᶜ:=by
      intro z hz hzW
      exact (not_lt_of_ge (infDist_le_dist_of_mem hzW)) (by rw [dist_comm];exact hz)
    have hCb:∀ t,‖M.H s (c i t)-a i‖≤r/2:=fun t=>hRel M E hEn _ _ (hsmall i t) s hs
    obtain ⟨l,hl,h0,hL,hdd⟩:=actual_half_ball_path_lift hQ hr hBall
      (fun t=>M.H s (c i t)) ((M.H s).continuous.comp (hc i)) rfl hCb v.property.1 v.property.2
    have hw:Q (l 1)=a (i+1):=by rw [(hL 1).2,hjoin i]
    refine ⟨⟨l 1,(hL 1).1,hw⟩,l,hl,h0,rfl,hL,hdd⟩
  choose! next lift hCont hL0 hL1 hLift hDD using hNext
  let x':∀ i,V i:=fun i=>Nat.rec (motive:=V) ⟨v,hv,hve⟩ (fun i u=>next i u) i
  let x:ℕ→ℂ:=fun i=>(x' i).val
  let l:ℕ→unitInterval→ℂ:=fun i=>lift i (x' i)
  refine ⟨x,l,rfl,fun i=>(x' i).property,?_,?_⟩
  · intro i
    exact ⟨hCont i (x' i),hL0 i (x' i),hL1 i (x' i),hLift i (x' i)⟩
  · intro k
    induction k with
    | zero => simp [x,x',dd_self]
    | succ k ih =>
      have h:=dd_tri hv (x' k).property.1 (x' (k+1)).property.1
      have hstep:dd (x k) (x (k+1))≤Real.log 3:=hDD k (x' k)
      have:=h.trans (add_le_add ih hstep)
      push_cast
      linarith
theorem relative_subdivision_closed {E:Set ℂ}(hEf:IsClosed E)(hE:E.Nonempty)
    {γ:ℝ→ℂ}(hγ:LocallyLipschitz γ)
    (hAvoid:∀ t∈Icc (0:ℝ) 1,γ t∉E){ℓ δ:ℝ}(hℓ:0≤ℓ)(hδ:0<δ)(hδ1:δ≤1)
    (hLen:len (ed E) γ 0 1≤ENNReal.ofReal ℓ):
    ∃ N:ℕ,(N:ℝ)≤4*ℓ/δ+1∧∃ t:ℕ→ℝ,Monotone t∧t 0=0∧t N=1∧
      (∀ i,t i∈Icc (0:ℝ) 1)∧
      ∀ i:ℕ,∀ s∈Icc (t i) (t (i+1)),‖γ s-γ (t i)‖≤δ*infDist (γ (t i)) E:=by
  obtain ⟨N,hN,t,ht,h0,h1,hLenStep⟩:=subdivide (measurable_ed E) hγ hℓ (by positivity : 0<δ/4) hLen
  let T:ℕ→ℝ:=fun i=>t (min i N)
  have hT0:T 0=0:=by simp [T,h0]
  have hTN:T N=1:=by simp [T,h1]
  have hTm:Monotone T:=fun i j hij=>ht (min_le_min_right _ hij)
  have hTB:∀ i,T i∈Icc (0:ℝ) 1:=fun i=>⟨by rw [←hT0];exact hTm (Nat.zero_le i),by
    change t (min i N)≤1
    rw [←h1];exact ht (min_le_right _ _)⟩
  refine ⟨N,by convert hN using 1 <;> ring,T,hTm,hT0,hTN,hTB,?_⟩
  intro i s hs
  by_cases hi:i<N
  · have hTi:T i=t i:=by simp [T,min_eq_left hi.le]
    have hTi':T (i+1)=t (i+1):=by simp [T,min_eq_left (show i+1≤N by omega)]
    have hLen':len (ed E) γ (T i) (T (i+1))≤ENNReal.ofReal (δ/4):=by rw [hTi,hTi'];exact hLenStep i
    let D:=infDist (γ (T i)) E
    have hD:0<D:=(hEf.notMem_iff_infDist_pos hE).1 (hAvoid _ (hTB i))
    have hR:∀ z∈ball (γ (T i)) (δ*D),1/(2*D)≤ed E z:=by
      intro z hz
      have hI:=infDist_le_infDist_add_dist (s:=E) (x:=z) (y:=γ (T i))
      have hn:dist z (γ (T i))<δ*D:=hz
      have hz0:z∉E:=by
        intro he
        have hh:=infDist_le_dist_of_mem he (x:=γ (T i))
        rw [dist_comm] at hh
        exact (not_lt_of_ge hh) (hn.trans_le (mul_le_mul_of_nonneg_right hδ1 hD.le |>.trans_eq (one_mul D)))
      have hpos:0 < infDist z E:=(hEf.notMem_iff_infDist_pos hE).1 hz0
      unfold ed
      rw [←one_div]
      refine one_div_le_one_div_of_le hpos ?_
      dsimp [D] at *
      nlinarith
    have hn:ENNReal.ofReal (δ/4)<ENNReal.ofReal ((1/(2*D))*(δ*D)):=by
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      have he:(1/(2*D))*(δ*D)=δ/2:=by field_simp
      rw [he];linarith
    have hstay:=stay hγ (a:=T i) (b:=T (i+1)) (d:=δ*D) (m:=1/(2*D)) (by positivity) hR
      (hLen'.trans_lt hn) s hs
    exact (mem_ball_iff_norm.1 hstay).le
  · have ht1:T i=1:=by simp [T,min_eq_right (show N ≤ i by omega),h1]
    have ht2:T (i+1)=1:=by simp [T,min_eq_right (show N ≤ i+1 by omega),h1]
    rw [ht1,ht2,mem_Icc] at hs
    have he:s=1:=le_antisymm hs.2 hs.1
    rw [ht1,he,sub_self,norm_zero]
    exact mul_nonneg hδ.le infDist_nonneg
theorem actual_motion_relative_passage_closed :
    ∃ C:ℝ,0<C∧∀ (M:GeneralMultibrot.Slod.Motion)
      (E:Set ℂ),IsClosed E→E.Nonempty→∀ s:ℂ,‖s‖≤1/2→
      ∀ Q:ℂ→ℂ,Univ (M.H s '' E)ᶜ Q→
      ∀ γ:ℝ→ℂ,LocallyLipschitz γ→(∀ t∈Icc (0:ℝ) 1,γ t∉E)→
      ∀ ℓ:ℝ,0≤ℓ→len (ed E) γ 0 1≤ENNReal.ofReal ℓ→
      ∀ U:ℝ→ℂ,ContinuousOn U (Icc (0:ℝ) 1)→
        (∀ t∈Icc (0:ℝ) 1,‖U t‖<1∧Q (U t)=M.H s (γ t))→
      dd (U 0) (U 1)≤C*(1+ℓ):=by
  obtain ⟨δ,hδ,hδ1,hPass⟩:=actual_motion_subdivided_passage_closed
  let C:ℝ:=(1+4/δ)*Real.log 3
  have hLog:0<Real.log 3:=Real.log_pos (by norm_num)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro M E hEf hEn s hs Q hQ γ hγ hAvoid ℓ hℓ hLen U hUc hU
  obtain ⟨N,hN,t,ht,ht0,htN,hTB,hRel⟩:=relative_subdivision_closed hEf hEn hγ hAvoid hℓ hδ hδ1 hLen
  let v:ℕ→unitInterval→ℝ:=fun i a=>t i+(t (i+1)-t i)*(a:ℝ)
  have hv:∀ i a,v i a∈Icc (t i) (t (i+1)):=by
    intro i a
    have hmono:=ht (Nat.le_succ i)
    dsimp [v]
    constructor <;> nlinarith [a.property.1,a.property.2]
  have hv01:∀ i a,v i a∈Icc (0:ℝ) 1:=fun i a=>
    ⟨(hTB i).1.trans (hv i a).1,(hv i a).2.trans (hTB (i+1)).2⟩
  have hv0:∀ i,v i 0=t i:=by simp [v]
  have hv1:∀ i,v i 1=t (i+1):=by intro i;dsimp [v];ring
  have hvc:∀ i,Continuous (v i):=by intro i;dsimp [v];fun_prop
  let c:ℕ→unitInterval→ℂ:=fun i a=>γ (v i a)
  have hc:∀ i,Continuous (c i):=fun i=>hγ.continuous.comp (hvc i)
  have hc0:∀ i,c i 0∉E:=fun i=>hAvoid _ (hv01 i 0)
  have hCJ:∀ i,c i 1=c (i+1) 0:=by intro i;dsimp [c];rw [hv1,hv0]
  have hsmall:∀ i a,‖c i a-c i 0‖≤δ*infDist (c i 0) E:=by
    intro i a
    dsimp [c]
    rw [hv0]
    exact hRel i _ (hv i a)
  have h0:‖U 0‖<1:=(hU 0 (by simp)).1
  have h0eq:Q (U 0)=M.H s (c 0 0):=by
    dsimp [c]
    rw [hv0,ht0]
    exact (hU 0 (by simp)).2
  obtain ⟨x,l,hx0,hxU,hl,hBound⟩:=hPass M E hEf hEn s hs Q hQ c hc hc0 hCJ hsmall (U 0) h0 h0eq
  have hx:∀ i,x i=U (t i):=by
    intro i
    induction i with
    | zero => rw [hx0,ht0]
    | succ i ih =>
      have huC:Continuous (U∘v i):=hUc.comp_continuous (hvc i) (hv01 i)
      have hE:∀ a:unitInterval,l i a=U (v i a):=by
        intro a
        apply lift_eq (q:=Q) isPreconnected_univ (hl i).1.continuousOn huC.continuousOn
          (fun a _=>hQ.inj_near ((hl i).2.2.2 a).1)
          (fun a _=>(((hl i).2.2.2 a).2).trans ((hU _ (hv01 i a)).2).symm)
          (mem_univ (0:unitInterval)) ?_ a (mem_univ _)
        rw [(hl i).2.1,ih,Function.comp_apply,hv0]
      have hEnd:=hE 1
      rwa [(hl i).2.2.1,hv1] at hEnd
  have hEnd:=hBound N
  rw [hx N,htN] at hEnd
  calc dd (U 0) (U 1)≤(N:ℝ)*Real.log 3:=hEnd
    _≤(4*ℓ/δ+1)*Real.log 3:=mul_le_mul_of_nonneg_right hN hLog.le
    _≤((1+4/δ)*(1+ℓ))*Real.log 3:=by
      apply mul_le_mul_of_nonneg_right _ hLog.le
      rw [show 4*ℓ/δ=(4/δ)*ℓ by ring]
      nlinarith [div_nonneg (show 0≤(4:ℝ) by norm_num) hδ.le,hℓ]
    _=C*(1+ℓ):=by dsimp [C];ring
end GeneralMultibrot.ActualMotionQuasisymmetry
