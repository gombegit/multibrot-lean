module

public import GeneralMultibrot.ContinuousZeroPersistence
public import GeneralMultibrot.ProperExterior

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ProperExterior

namespace GeneralMultibrot.ContinuousZeroPersistence

set_option maxHeartbeats 1000000

/-- Isolated zeros of actual holomorphic germs persist under locally
uniform continuous perturbations. No differentiability of approximate
functions is assumed, so the conclusion applies to moving ray profiles
constructed using the true topological exterior charts. -/
theorem analytic_zero_persists {ι : Type*} {l : Filter ι}
    {F : ℂ → ℂ} {G : ι→ℂ → ℂ} {c : ℂ} {V : Set ℂ}
    (hV : V∈𝓝 c) (hF : AnalyticAt ℂ F c) (hFc : F c=0)
    (hnc : ¬ ∀ᶠ z in 𝓝 c,F z=F c)
    (hG : ∀ᶠ i in l,ContinuousOn (G i) V)
    (hlim : TendstoUniformlyOn G F l V) :
    ∀ U∈𝓝 c,∀ᶠ i in l,∃ z∈U,G i z=0 := by
  intro U hU
  have hne : ∀ᶠ z in 𝓝[≠] c,F z≠F c :=
    (hF.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hnc
  obtain ⟨k,hk,b,hb,H,hH0,hH,hnormal⟩ := local_normal_form hF hne
  let e := (hH.hasStrictFDerivAt_equiv (by norm_num : (1:ℂ)≠0)).toOpenPartialHomeomorph H
  have hcS : c∈e.source := (hH.hasStrictFDerivAt_equiv (by norm_num : (1:ℂ)≠0)).mem_toOpenPartialHomeomorph_source
  have heH : ∀ z,e z=H z := fun _=>rfl
  have h0T : (0:ℂ)∈e.target := by rw [← hH0,← heH]; exact e.map_source hcS
  have h0c : e.symm 0=c := by
    calc
      e.symm 0=e.symm (e c) := congrArg e.symm hH0.symm
      _=c := e.left_inv hcS
  have hcont : ContinuousAt e.symm (0:ℂ) := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds h0T)
  have hcont' : Tendsto e.symm (𝓝 0) (𝓝 c) := h0c ▸ hcont.tendsto
  have hev : ∀ᶠ z : ℂ in 𝓝 0,z∈e.target ∧ e.symm z∈V ∧ e.symm z∈U ∧ F (e.symm z)-F c=b*H (e.symm z)^k :=
    (show ∀ᶠ z : ℂ in 𝓝 0,z∈e.target from e.open_target.mem_nhds h0T).and
      ((hcont'.eventually hV).and ((hcont'.eventually hU).and (hcont'.eventually hnormal)))
  obtain ⟨R,hR,hRball⟩ := Metric.mem_nhds_iff.1 hev
  let r := R/2
  have hr : 0<r := half_pos hR
  have hrR : r<R := by dsimp [r]; linarith
  have heq : ∀ z∈ball 0 R,F (e.symm z)=b*z^k := by
    intro z hz
    have h := (hRball hz).2.2.2
    rw [hFc,sub_zero,← heH,e.right_inv (hRball hz).1] at h
    exact h
  have hε : 0<‖b‖*r^k := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hlim
  filter_upwards [hG,hlim (‖b‖*r^k) hε] with i hi hnear
  let A : ℂ → ℂ := fun z=>G i (e.symm z)/b
  have hA : ContinuousOn A (ball 0 R) :=
    (hi.comp (e.symm.continuousOn.mono fun z hz=>(hRball hz).1)
      (fun z hz=>(hRball hz).2.1)).div_const _
  have hclose : ∀ z∈sphere 0 r,‖A z-z^k‖<r^k := by
    intro z hz
    have hzB := sphere_subset_ball hrR hz
    have hh := hnear (e.symm z) (hRball hzB).2.1
    rw [heq z hzB,dist_comm,dist_eq_norm] at hh
    dsimp [A]
    have he : G i (e.symm z)/b-z^k=(G i (e.symm z)-b*z^k)/b := by field_simp
    rw [he,norm_div,div_lt_iff₀ (norm_pos_iff.2 hb)]
    rw [mul_comm (r^k) ‖b‖]
    exact hh
  obtain ⟨z,hz,hzero⟩ := close_to_power_has_zero hr hrR hk hA hclose
  exact ⟨e.symm z,(hRball hz).2.2.1,(div_eq_zero_iff.mp hzero).resolve_right hb⟩

end GeneralMultibrot.ContinuousZeroPersistence
