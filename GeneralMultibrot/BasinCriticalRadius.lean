/- A degree-d critical radius necessarily tends to unit modulus at a
near-neutral positive return, and to zero at a superattracting center. -/
module
public import GeneralMultibrot.BasinBlaschkeReal
public import GeneralMultibrot.NearNeutralFixedMark

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function Finset
namespace GeneralMultibrot.BasinCriticalRadius
set_option maxHeartbeats 1000000

def criticalMultiplier (d:ℕ) (r:ℝ) : ℝ :=
  (d:ℝ)*r^(d-1)/(∑ j∈range d,r^(2*j))

lemma sum_pos {d:ℕ} (hd:0<d) {r:ℝ} (hr:0≤r) :
    0<∑ j∈range d,r^(2*j) := by
  have h := Finset.single_le_sum (f:=fun j:ℕ=>r^(2*j))
    (fun j _=>pow_nonneg hr _) (mem_range.mpr hd)
  simp at h
  linarith

lemma criticalMultiplier_eq {d:ℕ} (hd:2≤d) {r μ:ℝ} (hr:0≤r) (hr':r<1)
    (hEq:(1-r^(2*d))*μ=(d:ℝ)*r^(d-1)*(1-r^2)) :
    μ=criticalMultiplier d r := by
  have hsum := geom_sum_mul_neg (r^2) d
  simp only [←pow_mul] at hsum
  have hS : 0<∑ j∈range d,r^(2*j) := sum_pos (by omega) hr
  have hN : 1-r^2≠0 := by nlinarith
  unfold criticalMultiplier
  apply (eq_div_iff hS.ne').mpr
  apply mul_right_cancel₀ hN
  rw [mul_assoc,hsum]
  simpa [mul_comm μ (1-r^(2*d))] using hEq

lemma criticalMultiplier_continuousOn {d:ℕ} (hd:0<d) : ContinuousOn (criticalMultiplier d) (Icc 0 1) := by
  unfold criticalMultiplier
  exact (show ContinuousOn (fun r:ℝ=>(d:ℝ)*r^(d-1)) (Icc 0 1) by fun_prop).div
    (show ContinuousOn (fun r:ℝ=>∑ j∈range d,r^(2*j)) (Icc 0 1) by fun_prop)
    (fun r hr=>(sum_pos hd hr.1).ne')

lemma criticalMultiplier_lt_one {d:ℕ} (hd:2≤d) {r:ℝ} (hr:0≤r) (hr':r<1) :
    criticalMultiplier d r<1 := by
  let S := ∑ j∈range d,r^(2*j)
  have hS : 0<S := sum_pos (by omega) hr
  have hPair (j:ℕ) (hj:j∈range d) : 2*r^(d-1)≤r^(2*j)+r^(2*(d-1-j)) := by
    have hj' := mem_range.mp hj
    have he : r^j*r^(d-1-j)=r^(d-1) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [mul_comm 2 j,mul_comm 2 (d-1-j),pow_mul,pow_mul]
    nlinarith [sq_nonneg (r^j-r^(d-1-j))]
  have hs : 2*r^(d-1)<r^(2*0)+r^(2*(d-1-0)) := by
    have hrlt : r^(d-1)<1 := pow_lt_one₀ hr hr' (by omega)
    have hpos : 0<1-r^(d-1) := sub_pos.mpr hrlt
    simp only [mul_zero,pow_zero,tsub_zero]
    rw [mul_comm 2 (d-1),pow_mul]
    nlinarith [sq_pos_of_ne_zero hpos.ne']
  have hsum := Finset.sum_lt_sum (fun j hj=>hPair j hj)
    ⟨0,mem_range.mpr (by omega),hs⟩
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  have href : (∑ j∈range d,r^(2*(d-1-j)))=S := Finset.sum_range_reflect (f:=fun j:ℕ=>r^(2*j)) d
  rw [href] at hsum
  unfold criticalMultiplier
  rw [div_lt_iff₀ hS]
  rw [one_mul]
  change (d:ℝ)*r^(d-1)<S
  dsimp [S] at *
  linarith

theorem criticalRadius_tends_one {d:ℕ} (hd:2≤d) {ι:Type*} {l:Filter ι} [l.NeBot]
    {r μ:ι→ℝ} (hr:∀ᶠ i in l,0≤r i ∧ r i<1 ∧
      (1-r i^(2*d))*μ i=(d:ℝ)*r i^(d-1)*(1-r i^2))
    (hμ:Tendsto μ l (𝓝 1)) : Tendsto r l (𝓝[<] (1:ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.mpr ?_,hr.mono fun i hi=>hi.2.1⟩
  intro ε hε
  let R := max 0 (1-ε)
  have hR0 : 0≤R := le_max_left _ _
  have hR1 : R<1 := max_lt zero_lt_one (by linarith)
  have hcomp : IsCompact (Icc (0:ℝ) R) := isCompact_Icc
  obtain ⟨s,hs,hsMax⟩ := hcomp.exists_isMaxOn ⟨0,le_rfl,hR0⟩
    ((criticalMultiplier_continuousOn (show 0<d by omega)).mono (Icc_subset_Icc le_rfl hR1.le))
  have hs1 : criticalMultiplier d s<1 := criticalMultiplier_lt_one hd hs.1 (hs.2.trans_lt hR1)
  filter_upwards [hr,hμ.eventually_const_lt hs1] with i hi hMi
  rw [Real.dist_eq,abs_of_nonpos (by linarith [hi.2.1])] 
  by_contra! hb
  have hiR : r i≤R := (show r i≤1-ε by linarith).trans (le_max_right _ _)
  have hle : criticalMultiplier d (r i)≤criticalMultiplier d s := hsMax (show r i∈Icc 0 R from ⟨hi.1,hiR⟩)
  rw [←criticalMultiplier_eq hd hi.1 hi.2.1 hi.2.2] at hle
  linarith

end GeneralMultibrot.BasinCriticalRadius
