/- True shallow marked wire: actual circle has a fixed net, while
the radial arm's cumulative hyperbolic length determines its net.
This cleanly isolates just the uniform true arm-length theorem still
required in the source's center estimates. -/
module
public import GeneralMultibrot.UnboundedActualCenterNetLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
namespace GeneralMultibrot.UnboundedActualBaseWireNet
set_option maxHeartbeats 2500000

/-- Actual disk lift of the marked phase in the strictly positive
logarithmic half-plane is holomorphic. -/
lemma base_wire_lift_holo {d p:ℕ} {c:ℂ} (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p)
    {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y))) :
    DifferentiableOn ℂ A {y:ℂ|0<y.re}:=by
  obtain ⟨C,hC⟩:=G.chart j hj.le
  have hsub:{y:ℂ|0<y.re}⊆H:=fun y hy=>show 0≤y.re from le_of_lt (show 0<y.re from hy)
  have hExp:MapsTo (fun y:ℂ=>exp (-y)) {y:ℂ|0<y.re} (ball 0 1):=fun y hy=>by
    rw [mem_ball_zero_iff,norm_exp,Real.exp_lt_one_iff,neg_re]
    exact neg_neg_of_pos hy
  exact GeneralMultibrot.BoundedUniversalCoverCore.hol_lift (isOpen_lt continuous_const continuous_re) isOpen_ball
    hQ.diff hQ.deriv_ne (hAc.mono hsub) (fun y hy=>mem_ball1.mpr (hAm y (hsub hy)))
    (((show DifferentiableOn ℂ (G.H j) (ball 0 1) from hC.symm ▸ C.holo)).comp (by fun_prop) hExp)
    (fun y hy=>hAe y (hsub hy))

/-- A half-radian mesh on the actual base circle has uniform
hyperbolic mesh at most one. No center-specific disk geometry enters. -/
lemma actual_base_circle_distance {d p:ℕ} {c:ℂ} (G:MarkedPhaseFamily d p c)
    {j:ℕ} (hj:j<p) {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    {θ θ':ℝ} (h:|θ-θ'|≤1/2):
    dd (A ((Real.log 2:ℂ)-θ*I)) (A ((Real.log 2:ℂ)-θ'*I))≤1:=by
  have hl:=Real.log_two_gt_d9
  have hre:∀ x:ℝ,((Real.log 2:ℂ)-x*I).re=Real.log 2:=by
    intro x;rw [sub_re,ofReal_re,mul_I_re,ofReal_im];ring
  have hl0:0<Real.log 2:=by linarith
  set y:ℂ:=Real.log 2-θ*I with hy
  set y':ℂ:=Real.log 2-θ'*I with hy'
  have hw:0<y.re:=by rw [hre];exact hl0
  have hw':0<y'.re:=by rw [hre];exact hl0
  have hpd:∀ z∈ball (0:ℂ) 1,0<(hp y z).re:=fun z hz=>hp_re hw (mem_ball1.mp hz)
  have hF:DifferentiableOn ℂ (fun z=>A (hp y z)) (ball 0 1):=
    (base_wire_lift_holo G hj hQ hAc hAm hAe).comp
      (fun z hz=>(hasDerivAt_hp y (mem_ball1.mp hz)).differentiableAt.differentiableWithinAt) hpd
  have hFm:MapsTo (fun z=>A (hp y z)) (ball 0 1) (ball 0 1):=fun z hz=>mem_ball1.mpr (hAm _ (hpd z hz).le)
  have hz:=hpi_lt hw hw'
  have h2:=dd_map hF hFm (a:=0) (b:=hpi y y') (by simp) hz
  rw [hp_zero,hp_hpi hw hw'] at h2
  refine h2.trans ?_
  have h3:‖hpi y y'‖≤1/4/Real.log 2:=by
    have e1:‖y'-y‖≤1/2:=by
      have e:y'-y=((θ-θ':ℝ):ℂ)*I:=by rw [hy,hy'];push_cast;ring
      rw [e,norm_mul,norm_I,mul_one,norm_real];exact h
    have e2:2*Real.log 2≤‖y'+conj y‖:=by
      refine le_trans ?_ (re_le_norm _)
      rw [add_re,conj_re,hre,hre];linarith
    rw [hpi,norm_div,div_div,div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have h4:‖hpi y y'‖≤0.37:=h3.trans (by rw [div_le_iff₀ hl0];linarith)
  rw [←Real.exp_le_exp,exp_dd_zero hz,Pick.E,div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_one_gt_d9]

/-- One true point in each length bin of the radial arm and fourteen
fixed points on the circle are enough. V is an upper cumulative
hyperbolic length bound along the *actual* normalized arm. -/
theorem actual_base_wire_net {d p:ℕ} {c:ℂ} (G:MarkedPhaseFamily d p c)
    {j:ℕ} (hj:j<p) {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    {V:ℝ→ℝ} {L:ℝ} (hL:0≤L)
    (hV:∀ t∈Icc (0:ℝ) (Real.log 2),0≤V t∧V t≤L)
    (hVar:∀ s∈Icc (0:ℝ) (Real.log 2),∀ t∈Icc (0:ℝ) (Real.log 2),
      dd (A s) (A t)≤|V s-V t|):
    ∃ Ns:Finset ℂ,(Ns:Set ℂ)⊆wire ∧ (Ns.card:ℝ)≤L+15 ∧
      ∀ y∈wire,∃ y'∈Ns,dd (A y) (A y')≤1:=by
  classical
  have hp:=Real.pi_pos
  let m:=⌊L⌋₊
  let bins:ℕ→Set ℝ:=fun j=>{s|s∈Icc 0 (Real.log 2)∧⌊V s⌋₊=j}
  let pt:ℕ→ℝ:=fun j=>if h:(bins j).Nonempty then h.choose else 0
  have hpt:∀ j,(bins j).Nonempty→pt j∈bins j:=fun j h=>by simp only [pt,dite_eq_left h];exact h.choose_spec
  have hpt0:∀ j,pt j∈Icc (0:ℝ) (Real.log 2):=fun j=>by
    by_cases h:(bins j).Nonempty
    · exact (hpt j h).1
    · simp [pt,h,Real.log_nonneg (one_le_two (α:=ℝ))]
  let Y₁:Finset ℂ:=(Finset.range (m+1)).image (fun j=>((pt j:ℝ):ℂ))
  let Y₂:Finset ℂ:=(Finset.range 14).image (fun j:ℕ=>(Real.log 2:ℂ)-((min (j/2:ℝ) (2*π):ℝ):ℂ)*I)
  refine ⟨Y₁∪Y₂,?_ ,?_ ,?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with h|h
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
      exact Or.inl ⟨_,hpt0 j,rfl⟩
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
      exact Or.inr ⟨_,⟨by positivity,min_le_right _ _⟩,rfl⟩
  · have h1:(Y₁∪Y₂).card≤m+1+14:=by
      have a1:=Finset.card_union_le Y₁ Y₂
      have a2:Y₁.card≤m+1:=Finset.card_image_le.trans (by rw [Finset.card_range])
      have a3:Y₂.card≤14:=Finset.card_image_le.trans (by rw [Finset.card_range])
      omega
    have h2:(m:ℝ)≤L:=Nat.floor_le hL
    exact_mod_cast (show ((Y₁∪Y₂).card:ℝ)≤L+15 from by
      have h3:((Y₁∪Y₂).card:ℝ)≤m+1+14:=by exact_mod_cast h1
      linarith)
  · rintro y (⟨t,ht,rfl⟩|⟨θ,hθ,rfl⟩)
    · have hmem:t∈bins ⌊V t⌋₊:=⟨ht,rfl⟩
      have h1:=hpt _ ⟨t,hmem⟩
      have hr:⌊V t⌋₊∈Finset.range (m+1):=by
        rw [Finset.mem_range,Nat.lt_succ_iff];exact Nat.floor_le_floor (hV t ht).2
      refine ⟨_,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hr,rfl⟩),(hVar t ht _ h1.1).trans ?_⟩
      have q1:=Nat.floor_le (hV t ht).1
      have q2:=Nat.lt_floor_add_one (V t)
      have q3:=Nat.floor_le (hV _ h1.1).1
      have q4:=Nat.lt_floor_add_one (V (pt ⌊V t⌋₊))
      have he:⌊V (pt ⌊V t⌋₊)⌋₊=⌊V t⌋₊:=h1.2
      rw [he] at q3 q4
      rw [abs_le]
      exact ⟨by linarith,by linarith⟩
    · have h1:⌊2*θ⌋₊<14:=by
        rw [Nat.floor_lt (by linarith [hθ.1])]
        have:=Real.pi_lt_d2
        push_cast;linarith [hθ.2]
      have h2:=Nat.floor_le (show 0≤2*θ from by linarith [hθ.1])
      have h3:=Nat.lt_floor_add_one (2*θ)
      refine ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr h1,rfl⟩),
        actual_base_circle_distance G hj hQ hAc hAm hAe ?_⟩
      rw [min_eq_left (by linarith [hθ.2]),abs_le]
      exact ⟨by linarith,by linarith⟩

end GeneralMultibrot.UnboundedActualBaseWireNet
