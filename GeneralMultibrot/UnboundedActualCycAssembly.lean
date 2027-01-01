/-
Private GeneralMultibrot research development.
All true marked satellite log-cycle data of §15 except the separately
proved uniform center-family ratio. This bridge instantiates the real
polynomial and exact complex cycle, not a synthetic cycle.
-/
module
public import GeneralMultibrot.UnboundedActualCycLabels
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualCycAssembly
open UnboundedMarkedMultiplierCover UnboundedActualCycLabels
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot
set_option maxHeartbeats 1700000
variable [Deg : CuspDegree]

/-- Actual cycle in source notation after the true uniform near-ratio
bound is available. Critical avoidance and directed return field are
actual previously established polynomial results. -/
theorem actual_cyc_from_marked_log :
    ∃ ε : ℝ,0<ε ∧ ∀ {p k h : ℕ},2≤k→
      ∀ {c₀ z₀ : ℂ},ExactPeriodicPoint Deg.d c₀ z₀ p→
      ∀ {R K : ℝ},0<R→R≤ε→∀ C Z : ℂ→ℂ,
      AnalyticOnNhd ℂ C (logHalfPlane R)→AnalyticOnNhd ℂ Z (logHalfPlane R)→
      p*k∣k*h→(∀ r : ℕ, 0 < r → r < k →¬ p*k∣r*h)→
      (∀ s∈logHalfPlane R,ExactPeriodicPoint Deg.d (C s) (Z s) (p*k) ∧
        cycleMultiplier Deg.d (C s) (Z s) (p*k)=1+Complex.exp s ∧
        C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint Deg.d (C s) (Z s) h)→
      (∀ i j : ℤ,∀ s∈logHalfPlane R,¬ ((p*k:ℕ):ℤ)∣j-i→
        ‖mark Deg.d (p*k) C Z (i+h) s-mark Deg.d (p*k) C Z i s‖≤
          K*‖mark Deg.d (p*k) C Z j s-mark Deg.d (p*k) C Z i s‖)→
      (∀ j < p*k,∀ x : ℂ,Tendsto (fun s : ℂ=>
        let z := orbitPoint Deg.d (C s) (Z s) j
        let δ := orbitPoint Deg.d (C s) (Z (s+logTurn)) j-z
        let y := z+δ*x
        (orbitPoint Deg.d (C s) y (p*k)-y)/(δ*Complex.exp s))
        (comap re atBot)
        (𝓝 (UnboundedDirectedParabolicLimit.directedPetal k (Complex.exp (logTurn/(k:ℂ))) x)))→
      ∃ W : Cyc K (Real.log R), W.n=p*k ∧ W.k=k ∧ W.h=h ∧ W.c=C ∧
        W.w=mark Deg.d (p*k) C Z := by
  obtain ⟨ε,hε,hAvoid⟩ := UnboundedUniformCriticalAvoidance.actual_uniform_critical_avoidance
  refine ⟨ε,hε,?_⟩
  intro p k h hk c₀ z₀ hz R K hR hRε C Z hC hZ hkh hord hData hNear hDir
  let n := p*k
  have hn : 0<n := Nat.mul_pos hz.1 (by omega)
  let w := mark Deg.d n C Z
  have hWexact : ∀ s∈logHalfPlane R,∀ i : ℤ,ExactPeriodicPoint Deg.d (C s) (w i s) n :=
    fun s hs i=>mark_exact (hData s hs).1 i
  have hWne : ∀ s∈logHalfPlane R,∀ i j : ℤ,¬ (n:ℤ)∣j-i→w j s≠w i s :=
    fun s hs i j hij=>mark_ne (hData s hs).1 hij
  have hWmult : ∀ s∈logHalfPlane R,∀ i : ℤ,cycleMultiplier Deg.d (C s) (w i s) n=1+Complex.exp s := by
    intro s hs i
    unfold w mark
    rw [cycleMultiplier_periodic_shift (hData s hs).1.periodic,(hData s hs).2.1]
  have hNotNat : ¬ n∣h := by simpa [n] using hord 1 one_pos hk
  have hNotH : ¬ (n:ℤ)∣(h:ℤ) := by exact_mod_cast hNotNat
  have hTurn : ∀ i : ℤ,∀ s∈logHalfPlane R,w i (s+logTurn)=w (i+h) s := by
    intro i s hs
    rw [show w (i+h) s=orbitPoint Deg.d (C s) (w i s) h from mark_add_nat (hData s hs).1 i h]
    unfold w mark
    rw [(hData s hs).2.2.1,(hData s hs).2.2.2,←orbitPoint_add,←orbitPoint_add,add_comm]
  have hδ : ∀ s∈logHalfPlane R,∀ i : ℤ,w (i+h) s-w i s≠0 :=
    fun s hs i=>sub_ne_zero.2 (hWne s hs i (i+h) (by simpa using hNotH))
  let W : Cyc K (Real.log R) :=
    { n:=n,k:=k,h:=h,c:=C,w:=w,n_pos:=hn,two_le:=hk,
      kh:=by exact_mod_cast hkh
      ord:=fun r hr hrk=>by exact_mod_cast hord r hr hrk
      per:=fun i=>by unfold w mark;rw [idx_period hn]
      c_diff:=fun s hs=>(hC s hs).differentiableAt
      c_turn:=fun s hs=>(hData s hs).2.2.1
      w_diff:=fun i s hs=>(mark_analytic hC hZ i s hs).differentiableAt
      w_turn:=fun i s hs=>hTurn i s hs
      dyn:=fun i s hs=>by
        have he:=mark_add_nat (hData s hs).1 i 1
        simpa [w,orbitPoint,Function.iterate_one] using he.symm
      mult:=fun i s hs=>by
        have he := hasDerivAt_orbitPoint Deg.d (C s) (w i s) n
        rw [hWmult s hs i] at he
        exact he
      ne:=fun i j s hs hij=>hWne s hs i j hij
      near:=fun i j s hs hij=>hNear i j s hs hij
      free:=fun M s hs l hl i=>by
        have hM : 0<(M:ℝ)+3 := by positivity
        have hs' : s∈logHalfPlane R := by
          change s.re<Real.log R
          have hh := Real.log_pos (show 1<(M:ℝ)+3 by linarith [Nat.cast_nonneg (α:=ℝ) M])
          linarith
        have hm : ‖cycleMultiplier Deg.d (C s) (w i s) n-1‖≤ε/((M:ℝ)+3) := by
          rw [hWmult s hs' i,show (1+Complex.exp s:ℂ)-1=Complex.exp s by ring,norm_exp]
          refine (Real.exp_le_exp.2 hs.le).trans ?_
          rw [Real.exp_sub,Real.exp_log hR,Real.exp_log hM]
          exact div_le_div_of_nonneg_right hRε hM.le
        exact hAvoid Deg.d n M Deg.hd (C s) (w i s) (hWexact s hs' i) hm l hl
      root:=fun i x=>by
        have hh := hDir (idx n i) (idx_lt hn i) x
        have hLim : UnboundedDirectedParabolicLimit.directedPetal k (Complex.exp (logTurn/(k:ℂ))) x=Pk k x := by
          unfold UnboundedDirectedParabolicLimit.directedPetal Pk logTurn
          rfl
        rw [hLim] at hh
        refine hh.congr' ?_
        filter_upwards [tendsto_comap.eventually_lt_atBot (Real.log R)] with s hs
        have hδne := hδ s hs i
        have hδeq : orbitPoint Deg.d (C s) (Z (s+logTurn)) (idx n i)-
            orbitPoint Deg.d (C s) (Z s) (idx n i)=w (i+h) s-w i s := by
          change _=w (i+h) s-w i s
          have heq := hTurn i s hs
          unfold w mark at heq
          rw [(hData s hs).2.2.1] at heq
          rw [heq]
          rfl
        dsimp
        rw [hδeq]
        change (orbitPoint Deg.d (C s) (w i s+(w (i+h) s-w i s)*x) n-
          (w i s+(w (i+h) s-w i s)*x))/((w (i+h) s-w i s)*Complex.exp s)=_
        field_simp [hδne,Complex.exp_ne_zero s]
        simp only [orbitPoint]
        ring }
  exact ⟨W,rfl,rfl,rfl,rfl,rfl⟩

end GeneralMultibrot.UnboundedActualCycAssembly
