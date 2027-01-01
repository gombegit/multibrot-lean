/-
Private GeneralMultibrot research development.
Actual d-sensitive critical coefficient and rotation fan facts
used in the global closest-pair propagation (Jaswal Lemma A.2).
-/
module
public import GeneralMultibrot.UnboundedCuspOrbitGeometry

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
namespace GeneralMultibrot.UnboundedCuspCriticalCoefficient
open GeneralMultibrot.Levin GeneralMultibrot.ActualShortestPortraitSector
open UnboundedCuspOrbitGeometry

/-- Nontrivial rotated copies of any true noncritical cycle mark
cannot coincide with any true cycle mark. They are actual
additional punctures of the preimage surface; no two-symmetry
assumption is made. -/
theorem rotated_mark_not_in_cycle {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hp : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p≠0)
    {u : ℂ} (hu : u^d=1) (hu1 : u≠1) {b : ℂ} (hb : b∈marks d p c z) :
    u*b∉marks d p c z := by
  intro he
  obtain ⟨i,hi⟩ := hb
  obtain ⟨j,hj⟩ := he
  change orbitPoint d c z i=b at hi
  change orbitPoint d c z j=u*b at hj
  have hfi : orbitPoint d c z (i.val+1)=orbitPoint d c z (j.val+1) := by
    rw [orbitPoint_succ,orbitPoint_succ,hi,hj,mul_pow,hu,one_mul]
  have hsep:=orbitPoint_fin_injective hp
  have heq : (i.val+1)%p=(j.val+1)%p := by
    let a : Fin p := ⟨(i.val+1)%p,Nat.mod_lt _ hp.1⟩
    let b' : Fin p := ⟨(j.val+1)%p,Nat.mod_lt _ hp.1⟩
    have h : a=b' := hsep (by
      change orbitPoint d c z ((i.val+1)%p)=orbitPoint d c z ((j.val+1)%p)
      rw [←orbitPoint_mod_period hp.periodic (i.val+1),←orbitPoint_mod_period hp.periodic (j.val+1)]
      exact hfi)
    exact congrArg Fin.val h
  have hmEq : i.val+1 ≡ j.val+1 [MOD p] := heq
  have hij := Nat.ModEq.add_right_cancel' 1 hmEq
  have hv : i.val=j.val := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hij
  have hEq : b=u*b := hi.symm.trans ((congrArg (orbitPoint d c z) hv).trans hj)
  have hb0 : b≠0 := fun h=>hm ((cycleMultiplier_eq_zero_iff hd _ _ _).2 ⟨i,i.isLt,hi.trans h⟩)
  apply hu1
  exact mul_right_cancel₀ hb0 (by simpa using hEq.symm : u*b=1*b)

/-- The true coefficient of the first degree-d monomial in
f_c^i around the actual critical point. The required Cauchy bound
has the correct scale a^d even for d>2, and is applied to the
actual postcritical iterate rather than a chosen power model. -/
theorem actual_critical_coefficient_bound {d i : ℕ} (hd : 2≤d) (hi : 0 < i)
    {c b w : ℂ} (hw : w≠0) {a r E : ℝ} (ha : 0<a) (hr : 0<r)
    (hB : ∀ u : ℂ,‖u‖≤r→‖(orbitPoint d c ((a:ℂ)*u) i+b)/w‖≤E) :
    ‖cycleMultiplier d c c (i-1)‖*a^d≤E*‖w‖/r^d := by
  let H := fun v : ℂ=>(orbitPoint d c ((a:ℂ)^d*v+c) (i-1)+b)/w
  have hHd : Differentiable ℂ H := by
    intro v
    unfold H
    exact ((((hasDerivAt_orbitPoint d c ((a:ℂ)^d*v+c) (i-1)).comp v
      (((hasDerivAt_id v).const_mul ((a:ℂ)^d)).add_const c)).add_const b).div_const w).differentiableAt
  have hHb : ∀ v∈sphere (0:ℂ) (r^d),‖H v‖≤E := by
    intro v hv
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq v (by omega : 0<d)
    have hpow : ‖u‖^d=r^d := by
      rw [←norm_pow,hu,mem_sphere_zero_iff_norm.1 hv]
    have hun : ‖u‖≤r := by
      by_contra! h
      exact (ne_of_gt (pow_lt_pow_left₀ h hr.le (by omega : d≠0))) hpow
    have hf : orbitPoint d c ((a:ℂ)*u) i=orbitPoint d c ((a:ℂ)^d*v+c) (i-1) := by
      nth_rw 1 [show i=i-1+1 by omega,orbitPoint_add]
      congr 1
      rw [orbitPoint_succ,orbitPoint_zero,mul_pow,hu]
    simpa only [H,hf] using hB u hun
  have hD : HasDerivAt H (cycleMultiplier d c c (i-1)*(a:ℂ)^d/w) 0 := by
    have h := (((hasDerivAt_orbitPoint d c c (i-1)).comp_of_eq 0
      (((hasDerivAt_id 0).const_mul ((a:ℂ)^d)).add_const c) (by simp)).add_const b).div_const w
    simpa only [Function.comp_def,id_eq,mul_one,H] using h
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (pow_pos hr d)
    hHd.diffContOnCl hHb
  rw [hD.deriv,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at hh
  have hleft := (div_le_iff₀ (norm_pos_iff.2 hw)).1 hh
  calc
    _≤E/r^d*‖w‖ := hleft
    _=_ := by ring

end GeneralMultibrot.UnboundedCuspCriticalCoefficient
