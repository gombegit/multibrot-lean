module

public import GeneralMultibrot.NonrepellingClosure
public import GeneralMultibrot.KoebeQuarter
public import GeneralMultibrot.RayHarnack
public import GeneralMultibrot.RepellingRayContinuation

@[expose] public section

/-! Repelling periodic accessibility, using the actual degree-d return.
Strategy adapted from Kurik MLC/McLD.lean (Apache-2.0, pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296), where applicable.
The initial results establish the required local inverse disk and
repelling-point boundary property. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.RepellingRayStability

set_option maxHeartbeats 1000000

/-- An actual repelling periodic point is on the filled Julia frontier.
The Cauchy bound for all return iterates on any interior disk contradicts
exponential growth of the actual return multiplier. -/
theorem repelling_point_frontier {d n : ℕ} (hd : 2≤d) {c x : ℂ}
    (hn : 0<n) (hx : orbitPoint d c x n=x)
    (hrep : 1<‖cycleMultiplier d c x n‖) : x∈frontier (filledJuliaSet d c) := by
  have hfix : (criticalIter d c)^[n] x=x := hx
  have hx0 : greenPotential d c x=0 := by
    have he := greenPotential_iterate d hd c x n
    rw [hfix] at he
    have hp : 1<(d:ℝ)^n := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
    by_contra hne
    have hpos : 0<greenPotential d c x := lt_of_le_of_ne (greenPotential_nonneg d hd c x) (Ne.symm hne)
    nlinarith [mul_pos (sub_pos.2 hp) hpos]
  have hxK := (mem_filledJuliaSet_iff_green hd).2 hx0
  rw [frontier, (isClosed_filledJuliaSet hd c).closure_eq]
  refine ⟨hxK,?_⟩
  intro hin
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hin
  obtain ⟨R,hR⟩ := (isCompact_filledJuliaSet hd c).isBounded.exists_norm_le
  have hpow : ∀ k : ℕ,‖cycleMultiplier d c x n‖^k≤R/(r/2) := by
    intro k
    have hder := HasDerivAt.iterate x (hasDerivAt_orbitPoint d c x n) hfix k
    have hdiff : Differentiable ℂ (((criticalIter d c)^[n])^[k]) :=
      (differentiable_iterate d c n).iterate k
    have hb' : ∀ w∈sphere x (r/2),‖(((criticalIter d c)^[n])^[k]) w‖≤R := by
      intro w hw
      apply hR
      have hwK := interior_subset (hb (sphere_subset_ball (by linarith) hw))
      apply (mem_filledJuliaSet_iff_green hd).2
      rw [← Function.iterate_mul,greenPotential_iterate d hd,
        (mem_filledJuliaSet_iff_green hd).1 hwK,mul_zero]
    have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      hdiff.diffContOnCl hb'
    change HasDerivAt (((criticalIter d c)^[n])^[k]) _ _ at hder
    simpa [hder.deriv, norm_pow] using hC
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (R/(r/2)) hrep
  exact (not_lt_of_ge (hpow k)) hk

/-- Genuine local inverse of the polynomial return which strictly
contracts toward its fixed point throughout a closed disk. -/
theorem exists_contracting_inverse_disk {d n : ℕ} (hd : 2≤d) {c x : ℂ}
    (hn : 0<n) (hx : orbitPoint d c x n=x)
    (hrep : 1<‖cycleMultiplier d c x n‖) :
    ∃ g : ℂ→ℂ,∃ r>0,∃ L>1,
      ContinuousOn g (closedBall x r) ∧
      (∀ z∈closedBall x r,(criticalIter d c)^[n] (g z)=z) ∧
      (∀ z∈closedBall x r,‖g z-x‖≤‖z-x‖/L) ∧
      (∀ z∈closedBall x r,greenPotential d c z<1) := by
  let F := (criticalIter d c)^[n]
  have hF : AnalyticAt ℂ F x := (differentiable_iterate d c n).analyticAt x
  have hm : cycleMultiplier d c x n≠0 := norm_pos_iff.1 (lt_trans zero_lt_one hrep)
  have hs : HasStrictDerivAt F (cycleMultiplier d c x n) x := by
    rw [← deriv_iterate_eq_cycleMultiplier]
    exact hF.hasStrictDerivAt
  let e := (hs.hasStrictFDerivAt_equiv hm).toOpenPartialHomeomorph F
  have hxS : x∈e.source := (hs.hasStrictFDerivAt_equiv hm).mem_toOpenPartialHomeomorph_source
  have hEx : e x=x := hx
  have hxT : x∈e.target := hEx ▸ e.map_source hxS
  have hix : e.symm x=x := calc
    e.symm x=e.symm (e x) := congrArg e.symm hEx.symm
    _=x := e.left_inv hxS
  have hc : ContinuousAt e.symm x := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hxT)
  let L := (1+‖cycleMultiplier d c x n‖)/2
  have hL : 1<L := by dsimp [L]; linarith
  have hL' : L<‖cycleMultiplier d c x n‖ := by dsimp [L]; linarith
  have hcont : Continuous (fun z : ℂ=>‖secant d c z x n‖) :=
    ((continuous_secant_joint d n).comp (show Continuous (fun z : ℂ=>(c,z,x)) by fun_prop)).norm
  have hnear : ∀ᶠ z in 𝓝 x,L<‖secant d c z x n‖ :=
    hcont.continuousAt.eventually (lt_mem_nhds (by simpa [secant_diagonal] using hL'))
  obtain ⟨δ,hδ,hexp⟩ := Metric.mem_nhds_iff.1 hnear
  have hclose : ∀ᶠ z in 𝓝 x,e.symm z∈ball x δ := by
    have := hc.tendsto
    rw [hix] at this
    exact this.eventually (ball_mem_nhds _ hδ)
  have hgreen0 : greenPotential d c x=0 :=
    (mem_filledJuliaSet_iff_green hd).1
      (frontier_subset_closure (repelling_point_frontier hd hn hx hrep) |>
        (fun h => by simpa [(isClosed_filledJuliaSet hd c).closure_eq] using h))
  have hG : Continuous (greenPotential d c) := by
    exact (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hgreen : ∀ᶠ z in 𝓝 x,greenPotential d c z<1 :=
    hG.continuousAt.eventually (gt_mem_nhds (show greenPotential d c x < 1 by rw [hgreen0]; norm_num))
  have htarget : ∀ᶠ z in 𝓝 x,z∈e.target := e.open_target.mem_nhds hxT
  have hall : ∀ᶠ z in 𝓝 x,z∈e.target ∧ e.symm z∈ball x δ ∧ greenPotential d c z<1 :=
    htarget.and (hclose.and hgreen)
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.1 hall
  have hsub : closedBall x (r/2)⊆ball x r := closedBall_subset_ball (by linarith)
  refine ⟨e.symm,r/2,half_pos hr,L,hL,e.symm.continuousOn.mono (fun z hz=>(hrB (hsub hz)).1),
    fun z hz=>e.right_inv (hrB (hsub hz)).1,fun z hz=>?_,fun z hz=>(hrB (hsub hz)).2.2⟩
  have he := hexp (hrB (hsub hz)).2.1
  have hsx := secant_sub_identity d c (e.symm z) x n
  rw [hx,show orbitPoint d c (e.symm z) n=z from e.right_inv (hrB (hsub hz)).1] at hsx
  have hnorm := congrArg norm hsx
  rw [norm_mul] at hnorm
  apply (le_div_iff₀ (lt_trans zero_lt_one hL)).2
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left he.le (norm_nonneg _)

/-- First genuine exit along a continuous real-parameterized arc. -/
theorem first_exit {v : ℝ→ℝ} {s t r : ℝ} (hcont : Continuous v)
    (hst : s<t) (hs : v s<r) (ht : r<v t) :
    ∃ τ∈Ioo s t,v τ=r ∧ ∀ u∈Ico s τ,v u<r := by
  have hcompact : IsCompact (Icc s t∩v ⁻¹' Ici r) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hcont)
  obtain ⟨τ,hτ,hmin⟩ := hcompact.exists_isMinOn
    ⟨t,⟨⟨hst.le,le_rfl⟩,ht.le⟩⟩ continuous_id.continuousOn
  have hsmall : ∀ u∈Ico s τ,v u<r := by
    intro u hu
    by_contra! h
    exact not_le_of_gt hu.2 (hmin ⟨⟨hu.1,hu.2.le.trans hτ.1.2⟩,h⟩)
  have hsτ : s<τ := lt_of_le_of_ne hτ.1.1 (fun h=>not_le_of_gt hs (h▸hτ.2))
  have hlim : ∀ u∈Icc s τ,v u≤r := by
    have hcl : IsClosed (Icc s τ∩v ⁻¹' Iic r) :=
      isClosed_Icc.inter (isClosed_Iic.preimage hcont)
    have hsub : Ico s τ⊆Icc s τ∩v ⁻¹' Iic r :=
      fun u hu=>⟨⟨hu.1,hu.2.le⟩,(hsmall u hu).le⟩
    have h := closure_minimal hsub hcl
    rw [closure_Ico hsτ.ne] at h
    exact fun u hu=>(h hu).2
  have he : v τ=r := le_antisymm (hlim τ ⟨hsτ.le,le_rfl⟩) hτ.2
  exact ⟨τ,⟨hsτ,lt_of_le_of_ne hτ.1.2 (fun h=>ne_of_gt ht (h ▸ he))⟩,he,hsmall⟩

/-- If every successive exit time was too delayed, bounded-above exit
times would grow without bound. This supplies arbitrarily late short
passages in the accessibility proof, with no degree-dependent restriction. -/
theorem infinitely_many_short_passages {τ : ℕ→ℝ} {a B : ℝ} (ha : 0<a)
    (hB : ∀ j,τ j≤B) :
    ∀ N,∃ j≥N,τ (j+1)-(τ j-a)≤2*a := by
  intro N
  by_contra! h
  have hi : ∀ k : ℕ,τ N+(k:ℝ)*a≤τ (N+k) := by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      have hk := h (N+k) (by omega)
      rw [← add_assoc]
      push_cast
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((B-τ N)/a)
  rw [div_lt_iff₀ ha] at hk
  linarith [hi k,hB (N+k)]


end GeneralMultibrot.RepellingAccessibility
