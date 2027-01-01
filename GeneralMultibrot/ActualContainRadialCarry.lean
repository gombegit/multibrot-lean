/- General-degree physical marked motion across actual radial multiplier steps and the last near-attachment disk. Carries the entire labelled polynomial preimage, old-cycle points, and all finite critical-orbit marks. No LC or assumed quasiconformal composition. Source Kurik Transport123.lean §3; Apache-2.0 pinned reference. -/
module
public import GeneralMultibrot.ActualContainRadialSteps
public import GeneralMultibrot.ActualContainLoopChain
public import GeneralMultibrot.UnboundedActualBoundaryStepMotion
public import GeneralMultibrot.UnboundedActualTransportInitialMarks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualContainRadialSteps
open GeneralMultibrot.Slod
open GeneralMultibrot.ActualContainLoopMotion
open GeneralMultibrot.UnboundedActualMotionBoundaryLabels
open GeneralMultibrot.UnboundedActualBoundaryStepMotion
open GeneralMultibrot.UnboundedActualTransportInitialMarks
set_option maxHeartbeats 2200000

/-- Common exact analytic data for a genuine moving branch. The
finite-prefix exclusions are precisely supplied by the checked L41
source theorem on the multiplier disk and the final small disk. -/
structure Branch {ιW:Type*}(d n:ℕ)(S:Set ℂ)(c:ℂ → ℂ)(w:ιW → ℂ → ℂ):Prop where
  holo:DifferentiableOn ℂ c S
  wholo:∀i,DifferentiableOn ℂ (w i) S
  periodic:∀μ∈S,∀i,(criticalIter d (c μ))^[n] (w i μ)=w i μ
  distinct:∀μ∈S,Injective (fun i=>w i μ)
  orbit_distinct:∀μ∈S,μ≠0 → Injective (fun i:Fin n=>criticalOrbit d (c μ) (i+1))
  orbit_avoid:∀μ∈S,μ≠0 → ∀(i:Fin n) j,criticalOrbit d (c μ) (i+1)≠w j μ

/-- The true initial inverse critical marks lie in the actual chosen
center disks. Radius is fixed once the disk-spacing fraction S is fixed.
The supplied physical near-cycle estimate is exactly `actual_mark_near_phase_center`. -/
theorem actual_initial_marks_in_disks (S:ℝ)(hS:1≤S):
    ∃ρ>0,ρ≤1/2∧∀{ιW:Type*}{d n:ℕ}{c:ℂ → ℂ}{w:ιW → ℂ → ℂ}
      (M:Motion)(s:ℂ)(hs:‖s‖≤ρ)(i:ℕ)(j j':ιW)
      (hM:M.H s (w j 0)=w j s)(hM':M.H s (w j' 0)=w j' s)
      (hNear:‖criticalOrbit d (c s) i-w j s‖≤4*‖s‖/(1-‖s‖)^2*‖w j' s-w j s‖),
      (M.H s).symm (criticalOrbit d (c s) i)∈closedBall (w j 0) (‖w j' 0-w j 0‖/(16*S)):=by
  obtain ⟨ρ,hρ,hρ1,h⟩:=actual_initial_inverse_mark_small (1/(16*S)) (by positivity)
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro ιW d n c w M s hs i j j' hM hM' hNear
  have hNear':‖criticalOrbit d (c s) i-M.H s (w j 0)‖≤4*‖s‖/(1-‖s‖)^2*‖M.H s (w j' 0)-M.H s (w j 0)‖:=by
    rwa [hM,hM']
  have hdist:=h M s (w j 0) (w j' 0) (criticalOrbit d (c s) i) hs hNear'
  rw [mem_closedBall,dist_eq_norm]
  exact hdist.trans_eq (by ring)

/-- Full physical marked transport to the terminal parameter through
actual radial steps. Initial preimages p are deliberately not
identified with the center orbit: they are the inverse images under
the actual first holomorphic motion, to which the true inverse mark
estimate is applied. -/
theorem actual_radial_carry {ι ιW:Type*}{d n l:ℕ}(hd:2≤d)
    {c:ℂ → ℂ}{Γ Γ':ι → ℂ → ℂ}{w:ιW → ℂ → ℂ}
    {ζ:ℂ}(hζ:‖ζ‖=1){ρ ε:ℝ}(hρ:0<ρ)(hρ1:ρ≤1/2)(hε:0<ε)(hε1:ε≤1)
    (A:Branch d n (ball (0:ℂ) 1) c w)
    (A':Branch d n (last ζ ε '' ball (0:ℂ) 1) c w)
    (B:Boundary d ((l+1)*n) (ball (0:ℂ) 1) c Γ w)
    (B':Boundary d ((l+1)*n) (last ζ ε '' ball (0:ℂ) 1) c Γ' w)
    (hMatch:∀a,Γ a (last ζ ε 0)=Γ' a (last ζ ε 0))
    {t:ℂ}(ht:‖t‖≤1/2):
    ∃ m:ℕ,∃ M:ℕ → Motion,∃ s:ℕ → ℂ,∃ p:ℕ → ℂ,
      (m:ℝ)≤1+4/ρ*Real.log (16/ε)∧(∀j,‖s j‖≤1/2)∧s 0=(ρ:ℂ)*ζ∧
      (∀ν∈ball (0:ℂ) 1,∀i,(M 0).H ν (w i 0)=w i ν)∧
      (∀i,p i=((M 0).H (s 0)).symm (criticalOrbit d (c (s 0)) i))∧
      Carry d (l*n) c Γ Γ' w 0 (last ζ ε t) (totalMotion M s (m+2))∧
      (∀i:ℕ,0 < i → i ≤ n → totalMotion M s (m+2) (p i)=criticalOrbit d (c (last ζ ε t)) i):=by
  have hd0:0<d:=by omega
  obtain ⟨M₀,hM₀⟩:=actual_step_boundary_motion (l:=l) (m:=0) hd0 B (Nat.zero_le _) A.holo A.wholo A.periodic A.distinct
    (φ:=id) differentiableOn_id (fun _ hs=>hs)
    (fun _ _ i=>Fin.elim0 i) (fun _ _ i=>Fin.elim0 i)
  let s₀:ℂ:=(ρ:ℂ)*ζ
  have hs₀:‖s₀‖≤1/2:=by rw [show s₀=(ρ:ℂ)*ζ from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ.le,hζ,mul_one];exact hρ1
  have hs₀b:s₀∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (hs₀.trans_lt (by norm_num))
  let p:ℕ → ℂ:=fun i=>(M₀.H s₀).symm (criticalOrbit d (c s₀) i)
  have hStep:∀j:ℕ,∃H:Motion,Carry d (l*n) c Γ Γ w (rad ζ ρ ε j 0) (rad ζ ρ ε (j+1) 0) (H.H (time ζ ρ ε j)) ∧
      ∀i:ℕ,0 < i → i ≤ n → H.H (time ζ ρ ε j) (criticalOrbit d (c (rad ζ ρ ε j 0)) i)=criticalOrbit d (c (rad ζ ρ ε (j+1) 0)) i:=by
    intro j
    obtain ⟨H,hH⟩:=actual_step_boundary_motion (l:=l) (m:=n) hd0 B le_rfl A.holo A.wholo A.periodic A.distinct
      (φ:=rad ζ ρ ε j) (by unfold rad;fun_prop)
      (fun _ hs=>(rad_domain hζ hρ hρ1 hε hε1 j hs).1)
      (fun _ hs=>A.orbit_distinct _ (rad_domain hζ hρ hρ1 hε hε1 j hs).1 (rad_domain hζ hρ hρ1 hε hε1 j hs).2)
      (fun _ hs=>A.orbit_avoid _ (rad_domain hζ hρ hρ1 hε hε1 j hs).1 (rad_domain hζ hρ hρ1 hε hε1 j hs).2)
    have htj:time ζ ρ ε j∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 ((time_norm hζ hρ hρ1 hε j).trans_lt (by norm_num))
    exact ⟨H,rad_endpoint hρ hε j ▸ hH _ htj⟩
  choose Mr hMr using hStep
  let Mpre:ℕ → Motion:=fun
    | 0 => M₀
    | j+1 => Mr j
  let spre:ℕ → ℂ:=fun
    | 0 => s₀
    | j+1 => time ζ ρ ε j
  have hPre:∀j:ℕ,Carry d (l*n) c Γ Γ w 0 (rad ζ ρ ε j 0) (totalMotion Mpre spre (j+1))∧
      ∀i:ℕ,0 < i → i ≤ n → totalMotion Mpre spre (j+1) (p i)=criticalOrbit d (c (rad ζ ρ ε j 0)) i:=by
    intro j
    induction j with
    | zero=>
      have hr:rad ζ ρ ε 0 0=s₀:=by simp [rad,grid_zero hρ1 hε1,s₀]
      rw [hr]
      have he:totalMotion Mpre spre (0+1)=M₀.H s₀:=by
        apply Homeomorph.ext;intro z;simp [totalMotion,Mpre,spre]
      rw [he]
      exact ⟨(hM₀ s₀ hs₀b).1,fun i hi hin=>(M₀.H s₀).apply_symm_apply _⟩
    | succ j ih=>
      have hEq:totalMotion Mpre spre (j+1+1)=(totalMotion Mpre spre (j+1)).trans ((Mr j).H (time ζ ρ ε j)):=rfl
      rw [hEq]
      exact ⟨ih.1.trans (hMr j).1,fun i hi hin=>by rw [Homeomorph.trans_apply,ih.2 i hi hin,(hMr j).2 i hi hin]⟩
  obtain ⟨m,hm,hm'⟩:=grid_count hρ hρ1 hε hε1
  have hmEnd:rad ζ ρ ε m 0=last ζ ε 0:=by simp [rad,last,hm]
  have hBefore:=hPre m
  rw [hmEnd] at hBefore
  obtain ⟨Mlast,hMlast⟩:=actual_step_boundary_motion (l:=l) (m:=n) hd0 B' le_rfl A'.holo A'.wholo A'.periodic A'.distinct
    (φ:=last ζ ε) (by unfold last;fun_prop) (fun _ hu=>mem_image_of_mem _ hu)
    (fun _ hu=>A'.orbit_distinct _ (mem_image_of_mem _ hu) (last_domain hζ hε hε1 hu).2)
    (fun _ hu=>A'.orbit_avoid _ (mem_image_of_mem _ hu) (last_domain hζ hε hε1 hu).2)
  have htb:t∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (ht.trans_lt (by norm_num))
  have hafter:=hMlast t htb
  let M:ℕ → Motion:=fun j=>if j=m+1 then Mlast else Mpre j
  let s:ℕ → ℂ:=fun j=>if j=m+1 then t else spre j
  have hEq:∀j≤m+1,totalMotion M s j=totalMotion Mpre spre j:=by
    intro j hj
    induction j with
    | zero=>rfl
    | succ j ih=>
      have hn:j≠m+1:=by omega
      rw [totalMotion,totalMotion,ih (by omega)]
      simp [M,s,hn]
  have hM0:M 0=M₀:=by simp [M,Mpre]
  have hs0:s 0=s₀:=by simp [s,spre]
  have hLast:totalMotion M s (m+2)=(totalMotion Mpre spre (m+1)).trans (Mlast.H t):=by
    rw [totalMotion,hEq (m+1) le_rfl]
    simp [M,s]
  refine ⟨m,M,s,p,hm',?_,hs0,?_,?_,?_,?_⟩
  · intro j
    by_cases hj:j=m+1
    · simpa [s,hj] using ht
    · rw [show s j=spre j by simp [s,hj]]
      cases j with
      | zero=>exact hs₀
      | succ j=>exact time_norm hζ hρ hρ1 hε j
  · intro ν hν i
    rw [hM0]
    exact (hM₀ ν hν).1.marks i
  · intro i;rw [hM0,hs0]
  · rw [hLast]
    refine ⟨?_,?_⟩
    · intro a x hx
      change (criticalIter d (c (last ζ ε t)))^[l*n] (Mlast.H t (totalMotion Mpre spre (m+1) x))=Γ' a (last ζ ε t)
      exact hafter.1.lift a _ ((hBefore.1.lift a x hx).trans (hMatch a))
    · intro i;rw [Homeomorph.trans_apply,hBefore.1.marks,hafter.1.marks]
  · intro i hi hin;rw [hLast,Homeomorph.trans_apply,hBefore.2 i hi hin,hafter.2 i hi hin]

end GeneralMultibrot.ActualContainRadialSteps
