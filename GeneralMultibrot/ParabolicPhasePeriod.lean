/- Exact eventual periodic phase period equals the true immediate
Fatou component period. The proof uses actual holomorphic limit
profiles, the genuine Abel coordinate and a rotation intersection. -/
module

public import GeneralMultibrot.ParabolicPeriodTopology
public import GeneralMultibrot.ParameterRayClassification

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRayClassification
open GeneralMultibrot.ParabolicPeriodTopology
open GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.ParabolicPhasePeriod
set_option maxHeartbeats 1000000

theorem phase_period_add {d l q : ℕ} {u : ℂ}
    (hper : u^(d^(l+q))=u^(d^l)) (i : ℕ) :
    u^(d^(l+i+q))=u^(d^(l+i)) := by
  rw [show l+i+q=l+q+i by omega,pow_add,pow_mul,hper,← pow_mul,← pow_add]

theorem phase_period_multiple {d l q n : ℕ} {u : ℂ}
    (hper : u^(d^(l+q))=u^(d^l)) (hn : l≤n) (k : ℕ) :
    u^(d^(n+q*k))=u^(d^n) := by
  have h (a : ℕ) (ha : l≤a) : u^(d^(a+q))=u^(d^a) := by
    have h' := phase_period_add hper (a-l)
    rwa [Nat.add_sub_of_le ha] at h'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih]

/-- Exact primitive phase period does not decrease at a later
image address, despite noninjectivity of power on the whole circle. -/
theorem phase_distinct_before_period {d l q n p : ℕ} {u : ℂ}
    (hq : 0<q) (hper : u^(d^(l+q))=u^(d^l))
    (hmin : ∀ j : ℕ,0<j→j<q→u^(d^(l+j))≠u^(d^l))
    (hn : l≤n) (hp : 0<p) (hpq : p<q) :
    u^(d^(n+p))≠u^(d^n) := by
  intro h
  let k := n-l
  let j := q*k-k
  have hk : k≤q*k := by
    exact Nat.le_mul_of_pos_left k hq
  have hn' : n=l+k := by dsimp [k]; omega
  have hj : k+j=q*k := by dsimp [j]; omega
  have he := congrArg (fun x : ℂ=>x^(d^j)) h
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add] at he
  rw [show n+p+j=l+p+q*k by omega,show n+j=l+q*k by omega,
    phase_period_multiple hper (by omega : l≤l+p) k,
    phase_period_multiple hper le_rfl k] at he
  exact hmin p hp hpq he

/-- Exact integer displacement detected by the equality of
exponential loop coordinates. -/
theorem period_exponential_eq_integer {m : ℕ} (hm : 0<m) {x y : ℂ}
    (h : Complex.exp (2*Real.pi*Complex.I*x/(m:ℂ))=
      Complex.exp (2*Real.pi*Complex.I*y/(m:ℂ))) :
    ∃ j : ℤ,x=y+(j:ℂ)*(m:ℂ) := by
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨j,?_⟩
  have hp : (2:ℂ)*(Real.pi:ℂ)*Complex.I≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  field_simp [hmC,hp] at hj
  simpa [mul_comm] using hj

/-- Period obstruction from actual Abel return and profile
separation. This lemma uses only the genuine exact hypotheses
provided by the actual dynamical construction, not any ray
period or preperiod conclusion. -/
theorem primitive_phase_period_le_basin_period {d l n p q N : ℕ}
    (hd : 2≤d) (hp : 0<p) (hq : 0<q) (hpdiv : p∣q)
    {c u : ℂ} (hn : l≤n)
    (hper : u^(d^(l+q))=u^(d^l))
    (hmin : ∀ j : ℕ,0<j→j<q→u^(d^(l+j))≠u^(d^l))
    {U : Set ℂ} (_hUo : IsOpen U)
    (hPU : MapsTo ((criticalIter d c)^[p]) U U)
    {Ψ : ℂ→ℂ} (hΨ : DifferentiableOn ℂ Ψ U)
    (hShift : ∀ z∈U,Ψ ((criticalIter d c)^[p] z)=Ψ z+1)
    (hFib : ∀ z∈U,∀ w∈U,Ψ z=Ψ w →
      ∃ j : ℕ,((criticalIter d c)^[N*q])^[j] z=((criticalIter d c)^[N*q])^[j] w)
    {g : ℕ→ℂ→ℂ}
    (hG : ContinuousOn (g n) profileDomain)
    (hGmap : MapsTo (g n) profileDomain U)
    (hstep : ∀ i w,w∈profileDomain→g (i+1) w=criticalIter d c (g i w))
    (hscale : ∀ i k,u^(d^(i+k))=u^(d^i)→∀ w∈profileDomain,g (i+k) w=g i ((d:ℂ)^k*w))
    (hdis : ∀ i j,u^(d^i)≠u^(d^j)→Disjoint (g i '' profileDomain) (g j '' profileDomain)) :
    q≤p := by
  by_contra! hpq
  obtain ⟨m,hm⟩ := hpdiv
  have hm0 : 0<m := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hm; omega
  let f := criticalIter d c
  let P := f^[p]
  let Q := f^[q]
  let F := f^[N*q]
  have hQ : Q=P^[m] := by dsimp [Q,P]; rw [hm,Function.iterate_mul]
  have hIter (i j : ℕ) (w : ℂ) (hw : w∈profileDomain) :
      f^[j] (g i w)=g (i+j) w := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,Nat.add_succ,hstep _ _ hw]
  have hShiftI (z : ℂ) (hz : z∈U) (j : ℕ) : Ψ (P^[j] z)=Ψ z+(j:ℂ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',hShift _ (hPU.iterate _ hz),ih]
      push_cast; ring
  have hQU : MapsTo Q U U := hQ.symm ▸ hPU.iterate m
  have hShiftQ (z : ℂ) (hz : z∈U) (j : ℕ) : Ψ (Q^[j] z)=Ψ z+(m:ℂ)*(j:ℂ) := by
    rw [hQ,← Function.iterate_mul,hShiftI _ hz,Nat.cast_mul]
  have hqp : u^(d^(n+q))=u^(d^n) := by
    simpa using phase_period_multiple hper hn 1
  have hphase : u^(d^(n+p))≠u^(d^n) := phase_distinct_before_period hq hper hmin hn hp hpq
  let w : unitInterval→ℂ := fun t=>((1+(t:ℝ)*(((d:ℝ)^q)-1):ℝ):ℂ)
  have hwDom (t : unitInterval) : w t∈profileDomain := by
    have hdq : 1<(d:ℝ)^q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hq.ne'
    change (1:ℝ)/2 < (w t).re
    simp only [w,Complex.ofReal_re]
    have h₀ := mul_nonneg t.2.1 (sub_nonneg.mpr hdq.le)
    linarith
  have hwCont : Continuous w := by unfold w; fun_prop
  have hw0 : w 0=1 := by simp [w]
  have hw1 : w 1=(d:ℂ)^q := by
    have he : w 1=1+(((d:ℝ)^q)-1:ℝ) := by simp [w]
    rw [he,← Complex.ofReal_natCast,← Complex.ofReal_pow]
    push_cast; ring
  let γ : Path (Ψ (g n 1)) (Ψ (g n ((d:ℂ)^q))) :=
    { toFun := fun t=>Ψ (g n (w t))
      continuous_toFun := (hΨ.continuousOn.comp hG hGmap).comp_continuous hwCont hwDom
      source' := by rw [hw0]
      target' := by rw [hw1] }
  have hEnd : Ψ (g n ((d:ℂ)^q))=Ψ (g n 1)+(m:ℂ) := by
    have he := hscale n q hqp 1 one_mem_profileDomain
    rw [mul_one,← hIter n q 1 one_mem_profileDomain] at he
    rw [← he,show f^[q]=Q from rfl,show Q=P^[m] from hQ,hShiftI _ (hGmap one_mem_profileDomain)]
  obtain ⟨s,t,hSame⟩ := periodic_arc_rotation_intersection hm0 γ hEnd
  let x := g n (w s)
  let y := g (n+p) (w t)
  have hyEq : y=P (g n (w t)) := (hIter n p _ (hwDom t)).symm
  have hxU : x∈U := hGmap (hwDom s)
  have hyU : y∈U := hyEq.symm ▸ hPU (hGmap (hwDom t))
  have hγy : γ t+1=Ψ y := by
    change Ψ (g n (w t))+1=Ψ y
    rw [hyEq,hShift _ (hGmap (hwDom t))]
  rw [hγy] at hSame
  obtain ⟨j,hj⟩ := period_exponential_eq_integer hm0 (show
    Complex.exp (2*Real.pi*Complex.I*(Ψ x)/(m:ℂ))=
      Complex.exp (2*Real.pi*Complex.I*(Ψ y)/(m:ℂ)) from hSame)
  let j₁ := (-j).toNat
  let j₂ := j.toNat
  have hjCast : (j:ℂ)=(j₂:ℂ)-(j₁:ℂ) := by
    exact_mod_cast (Int.toNat_sub_toNat_neg j).symm
  let x' := Q^[j₁] x
  let y' := Q^[j₂] y
  have hx' : x'∈U := hQU.iterate _ hxU
  have hy' : y'∈U := hQU.iterate _ hyU
  have he : Ψ x'=Ψ y' := by
    rw [show x'=Q^[j₁] x from rfl,show y'=Q^[j₂] y from rfl,hShiftQ _ hxU,hShiftQ _ hyU]
    rw [hj,hjCast]; ring
  obtain ⟨k,hcollapse⟩ := hFib _ hx' _ hy' he
  have hX : F^[k] x'=g (n+q*j₁+q*(N*k)) (w s) := by
    dsimp [F,x',Q,x]
    rw [← Function.iterate_mul,← Function.iterate_mul,
      hIter n (q*j₁) _ (hwDom s),show N*q*k=q*(N*k) by ring,hIter _ _ _ (hwDom s)]
  have hY : F^[k] y'=g (n+p+q*j₂+q*(N*k)) (w t) := by
    dsimp [F,y',Q,y]
    rw [← Function.iterate_mul,← Function.iterate_mul,
      hIter (n+p) (q*j₂) _ (hwDom t),show N*q*k=q*(N*k) by ring,hIter _ _ _ (hwDom t)]
  have hne : u^(d^(n+q*j₁+q*(N*k)))≠u^(d^(n+p+q*j₂+q*(N*k))) := by
    rw [phase_period_multiple hper (by omega : l≤n+q*j₁) (N*k),
      phase_period_multiple hper hn j₁,
      phase_period_multiple hper (by omega : l≤n+p+q*j₂) (N*k),
      phase_period_multiple hper (by omega : l≤n+p) j₂]
    exact hphase.symm
  change F^[k] x'=F^[k] y' at hcollapse
  rw [hX,hY] at hcollapse
  exact Set.disjoint_left.mp (hdis _ _ hne) ⟨w s,hwDom s,rfl⟩
    ⟨w t,hwDom t,hcollapse.symm⟩

end GeneralMultibrot.ParabolicPhasePeriod
