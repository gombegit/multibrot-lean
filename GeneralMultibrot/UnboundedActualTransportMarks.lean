/- Every actual positive critical-orbit point in an attracting
component has uniformly bounded true internal modulus in its phase
chart. The exact degree-d critical radius and Schwarz contraction
give the required finite-mark distances for Transport122 §8. -/
module
public import GeneralMultibrot.UnboundedActualFamilyCriticalRadius
public import GeneralMultibrot.UnboundedDelayBasinRatio
public import GeneralMultibrot.UnboundedTransportMarkDistortion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualFirstReturnLifting
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.UnboundedDelayBasinRatio
open GeneralMultibrot.UnboundedTransportMarkDistortion GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.UnboundedActualTransportMarks
set_option maxHeartbeats 1800000

def phaseChart {d p:ℕ}{H:Set ℂ}(F:Family d p H)(s:H)(i:ℕ):ℂ→ℂ:=
  (criticalIter d (s:ℂ))^[i] ∘ (F.G s).ψ

theorem phaseChart_inj {d p:ℕ}(hd:2≤d){H:Set ℂ}(F:Family d p H)(s:H)
    {i:ℕ}(hi:i<p):InjOn (phaseChart F s i) (ball 0 1):=by
  obtain ⟨_,_,_,_,hc,hPer,hmin⟩:=actual_attracting_criticalValue_period hd (F.a_spec s).2.1 (F.a_spec s).2.2
  have hp:0<p:=(F.a_spec s).2.1.1
  obtain ⟨_,hB,_,_,_,_,_⟩:=criticalValue_firstReturn_prefix hd hc hp hPer hmin
  intro x hx y hy hEq
  apply (F.G s).ψbij.injOn hx hy
  apply hB.injOn ((F.G s).ψbij.mapsTo hx) ((F.G s).ψbij.mapsTo hy)
  change (criticalIter d (s:ℂ))^[i] ((F.G s).ψ x)=(criticalIter d (s:ℂ))^[i] ((F.G s).ψ y) at hEq
  rw [show p-1=p-1-i+i by omega,iterate_add_apply,iterate_add_apply,hEq]

theorem phaseChart_holo {d p:ℕ}{H:Set ℂ}(F:Family d p H)(s:H)(i:ℕ):
    DifferentiableOn ℂ (phaseChart F s i) (ball 0 1):=
  (iterate_holo d (s:ℂ) i).differentiableOn.comp (F.G s).ψholo (mapsTo_univ _ _)

theorem actual_mark_modulus {d p:ℕ}(hd:2≤d){H:Set ℂ}(F:Family d p H)(s:H)
    {j:ℕ}(hj:0<j):
    ∃ b∈ball (0:ℂ) 1,‖b‖≤‖F.u s‖∧
      orbitPoint d (s:ℂ) 0 j=phaseChart F s ((j-1)%p) b:=by
  let v:=F.v s
  let G:=F.returnMap s
  have hv:v∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (F.data s).2.1
  have hu:‖F.u s‖<1:=(F.data s).1
  have hvu:‖v‖≤‖F.u s‖:=by
    have he:=congrArg norm (F.data s).2.2.2.2.2.1
    rw [norm_neg,norm_mul,(F.data s).2.2.1,one_mul,norm_pow,norm_neg] at he
    change ‖v‖=‖F.u s‖^d at he
    rw [he]
    simpa using pow_le_pow_of_le_one (norm_nonneg (F.u s)) hu.le (show 1≤d by omega)
  have hG:MapsTo G (ball 0 1) (ball 0 1):=F.disk_maps hd s
  have hnorm:∀z∈ball (0:ℂ) 1,‖G z‖≤‖z‖:=fun z hz=>
    Complex.norm_le_norm_of_mapsTo_ball (F.disk_holo hd s)
      (hG.mono_right ball_subset_closedBall) (F.disk_zero hd s) (mem_ball_zero_iff.1 hz)
  have hAll (m:ℕ):‖G^[m] v‖≤‖v‖:=by
    induction m with
    |zero=>simp
    |succ m ih=>rw [iterate_succ_apply'];exact (hnorm _ (hG.iterate m hv)).trans ih
  let m:ℕ:=(j-1)/p
  let b:=G^[m] v
  refine ⟨b,hG.iterate m hv,(hAll m).trans hvu,?_⟩
  obtain ⟨_,_,_,_,hcI,_,_⟩:=actual_attracting_criticalValue_period hd (F.a_spec s).2.1 (F.a_spec s).2.2
  have hc:(s:ℂ)∈fatouComponent d s s:=mem_connectedComponentIn hcI
  have hψ:(F.G s).ψ v=(s:ℂ):=by
    rw [show v=(F.G s).φ s from (F.data s).2.2.2.1]
    exact (F.G s).inv.2 hc
  have hSemi:=F.disk_iterate_semi hd s m v hv
  rw [hψ] at hSemi
  change (criticalIter d (s:ℂ))^[p*m] (s:ℂ)=(F.G s).ψ b at hSemi
  have h1:criticalIter d (s:ℂ) 0=s:=by simp [criticalIter,zero_pow (by omega:d≠0)]
  have he:j=(j-1)%p+p*m+1:=by dsimp [m];have hh:=Nat.mod_add_div (j-1) p;omega
  change (criticalIter d (s:ℂ))^[j] 0=(criticalIter d (s:ℂ))^[(j-1)%p] ((F.G s).ψ b)
  rw [←hSemi]
  calc _=(criticalIter d (s:ℂ))^[(j-1)%p+p*m+1] 0:=by congr 1
    _=(criticalIter d (s:ℂ))^[(j-1)%p+p*m] (criticalIter d (s:ℂ) 0):=by rw [iterate_succ_apply]
    _=_:=by rw [h1,iterate_add_apply]

theorem phaseChart_omits_julia {d p:ℕ}(hd:2≤d){H:Set ℂ}(F:Family d p H)(s:H)
    {q:ℂ}(hq:q∉interior (filledJuliaSet d s))(i:ℕ):
    ∀ b∈ball (0:ℂ) 1,phaseChart F s i b≠q:=by
  intro b hb hEq
  have hI: (F.G s).ψ b∈interior (filledJuliaSet d s):=
    connectedComponentIn_subset _ _ ((F.G s).ψbij.mapsTo hb)
  have hIt (j:ℕ):(criticalIter d (s:ℂ))^[j] ((F.G s).ψ b)∈interior (filledJuliaSet d s):=by
    induction j with
    |zero=>exact hI
    |succ j ih=>
      rw [iterate_succ_apply']
      rwa [←preimage_interior_filled hd (s:ℂ)] at ih
  exact hq (hEq ▸ hIt i)

/-- Actual finite-cycle mark lower bound for every positive iterate.
No estimate restricted to the first period is assumed afterwards. -/
theorem actual_transport_marks_distance {d p:ℕ}(hd:2≤d){H:Set ℂ}
    (F:Family d p H)(s:H){q:ℂ}(hq:q∉interior (filledJuliaSet d s))
    {j:ℕ}(hj:0<j):
    ∃ i:ℕ,0 < i ∧ i ≤ p ∧
      (1-‖F.u s‖)^4/16*‖orbitPoint d (s:ℂ) 0 i-q‖≤
        ‖orbitPoint d (s:ℂ) 0 j-q‖:=by
  have hp:0<p:=(F.a_spec s).2.1.1
  let i:ℕ:=(j-1)%p+1
  have hi:i≤p:=Nat.mod_lt _ hp
  have hi0:0 < i :=by dsimp[i];omega
  obtain ⟨x,hx,hxu,hxE⟩:=actual_mark_modulus hd F s hi0
  obtain ⟨y,hy,hyu,hyE⟩:=actual_mark_modulus hd F s hj
  have he:(i-1)%p=(j-1)%p:=by simp [i]
  rw [he] at hxE
  refine ⟨i,hi0,hi,?_⟩
  rw [hxE,hyE]
  exact two_marks_comparison (phaseChart_holo F s _)
    (phaseChart_inj hd F s (Nat.mod_lt _ hp))
    (phaseChart_omits_julia hd F s hq _) (F.data s).1 hxu hyu

/-- The marked parameter coordinate (multiplier = μ^(d−1))
dominates the genuine critical radius. This retains the same radial
parameter scale in every degree. -/
theorem actual_critical_radius_le_marked_coordinate {d p:ℕ}(hd:2≤d)
    {H:Set ℂ}(F:Family d p H)(s:H){μ:ℂ}
    (hμ:cycleMultiplier d (s:ℂ) (F.a s) p=μ^(d-1)):
    ‖F.u s‖≤‖μ‖:=by
  let r:=‖F.u s‖
  have hr:0≤r:=norm_nonneg _
  have hr1:r<1:=(F.data s).1
  have hR:0<1-r^2:=by nlinarith
  have hPow:1-r^(2*d)≤(d:ℝ)*(1-r^2):=by
    rw [pow_mul]
    exact one_sub_pow_le (by positivity : 0≤r^2) (by nlinarith) d
  have hEq:=F.multiplier_relation hd s
  rw [hμ,norm_pow] at hEq
  change (1-r^(2*d))*‖μ‖^(d-1)=(d:ℝ)*r^(d-1)*(1-r^2) at hEq
  rw [mul_comm (1-r^(2*d))] at hEq
  have hP:=mul_le_mul_of_nonneg_left hPow (by positivity:0≤‖μ‖^(d-1))
  rw [hEq] at hP
  have hdPos:0<(d:ℝ)*(1-r^2):=by positivity
  have hp:r^(d-1)≤‖μ‖^(d-1):=le_of_mul_le_mul_right
    (show r^(d-1)*((d:ℝ)*(1-r^2))≤‖μ‖^(d-1)*((d:ℝ)*(1-r^2)) by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hP) hdPos
  exact le_of_pow_le_pow_left₀ (by omega:d-1≠0) (norm_nonneg _) hp

end GeneralMultibrot.UnboundedActualTransportMarks
