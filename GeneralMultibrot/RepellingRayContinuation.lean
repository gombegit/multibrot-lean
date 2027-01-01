module

public import GeneralMultibrot.ActualPeriodicParameterLanding

@[expose] public section

/-! Uniform near-landing continuation of actual periodic and preperiodic
dynamical rays at repelling cycles. This is the dynamical stability input
for the finite parameter-ray landing candidate classification. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.RepellingRayContinuation
open DynamicalBoettcherGlobal DynamicalRays RepellingRayStability
open PeriodicParameterExclusion

set_option maxHeartbeats 1200000

variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
include hd C

/-- Uniform captured fundamental segments follow from actual joint
Böttcher continuity in dynamical point and parameter. -/
theorem uniform_segment {c₀ u z₀ : ℂ} {T q ε : ℝ}
    (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    (hT : 0<T) (hseg0 : ∀ t∈Icc T (q*T),‖rayPt χ c₀ u t-z₀‖<ε) :
    ∀ᶠ c in 𝓝 c₀,∀ t∈Icc T (q*T),‖rayPt χ c u t-z₀‖<ε := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have ht0 := hT.trans_le ht.1
  have hD : (c₀,(Real.exp t:ℂ)*u)∈dynamicalRound d :=
    target_any hu (by rw [greenPotential_zero_of_mem hd hc₀]; exact ht0)
  have hgcont : Continuous (fun c:ℂ=>greenPotential d c 0) := continuous_parameterPotential d hd
  have hDopen : IsOpen (dynamicalRound d) := by
    change IsOpen {p : ℂ × ℂ | Real.exp (greenPotential d p.1 0)<‖p.2‖}
    exact isOpen_lt (Real.continuous_exp.comp (hgcont.comp continuous_fst)) continuous_snd.norm
  have hinput : Continuous (fun p : ℂ × ℝ=>(p.1,(Real.exp p.2:ℂ)*u)) := by fun_prop
  have hχ : ContinuousAt χ (c₀,(Real.exp t:ℂ)*u) := C.chi_cont.continuousAt (hDopen.mem_nhds hD)
  have hchi : ContinuousAt (fun p : ℂ × ℝ=>rayPt χ p.1 u p.2) (c₀,t) := by
    change ContinuousAt (χ ∘ fun p : ℂ × ℝ=>(p.1,(Real.exp p.2:ℂ)*u)) (c₀,t)
    exact ContinuousAt.comp_of_eq (f:=fun p : ℂ × ℝ=>(p.1,(Real.exp p.2:ℂ)*u))
      (x:=(c₀,t)) hχ hinput.continuousAt rfl
  have hnorm : ContinuousAt (fun p : ℂ × ℝ=>‖rayPt χ p.1 u p.2-z₀‖) (c₀,t) :=
    (hchi.sub continuousAt_const).norm
  have hv : (fun p : ℂ × ℝ=>‖rayPt χ p.1 u p.2-z₀‖) (c₀,t)<ε := hseg0 t ht
  exact hnorm.eventually (Iio_mem_nhds hv)

/-- Actual periodic ray tails persist uniformly near a repelling landing
point for moving parameters, all the way down to their critical height. -/
theorem periodic_ray_persistent_tail {c₀ z₀ u : ℂ} (hc₀ : c₀∈multibrotSet d)
    (hu : ‖u‖=1) {n : ℕ} (hn : 0<n) (hphase : u^(d^n)=u)
    (hfix : orbitPoint d c₀ z₀ n=z₀) (hrep : 1<‖cycleMultiplier d c₀ z₀ n‖)
    (hland : Tendsto (rayPt χ c₀ u) (𝓝[>] 0) (𝓝 z₀)) :
    ∀ ε>0,∃ T>0,∀ᶠ c in 𝓝 c₀,∀ t∈Ioc (greenPotential d c 0) T,‖rayPt χ c u t-z₀‖<ε := by
  intro ε hε
  have hne : cycleMultiplier d c₀ z₀ n≠1 := by intro h; rw [h,norm_one] at hrep; exact lt_irrefl _ hrep
  obtain ⟨ψ,hψ0,hψ,hperiod⟩ := exists_analytic_periodic_branch hfix hne
  obtain ⟨L,hL,η,hη,δ,hδ,hexp⟩ := uniform_repelling_expansion hrep hψ.continuousAt hψ0 hperiod
  let r := min δ (ε/2)
  have hr : 0<r := lt_min hδ (half_pos hε)
  have hrδ : r≤δ := min_le_left _ _
  have hrε : r≤ε/2 := min_le_right _ _
  let q : ℝ := (d:ℝ)^n
  have hq : 1<q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hclose : ∀ᶠ t in 𝓝[>] (0:ℝ),‖rayPt χ c₀ u t-z₀‖<r/4 := by
    simpa only [dist_eq_norm] using hland.eventually (ball_mem_nhds _ (by positivity : 0<r/4))
  obtain ⟨s,hs,hsin⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hclose
  let T := s/(q+1)
  have hT : 0<T := div_pos (show 0<s from hs) (by linarith)
  have hTs : q*T≤s := by
    dsimp [T]
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0<q+1)]
    have hsp : 0<s := hs
    nlinarith
  have hseg0 : ∀ t∈Icc T (q*T),‖rayPt χ c₀ u t-z₀‖<r/2 := by
    intro t ht
    have h := hsin ⟨hT.trans_le ht.1,ht.2.trans hTs⟩
    change ‖rayPt χ c₀ u t-z₀‖<r/4 at h
    linarith
  have hseg := uniform_segment hd C hc₀ hu hT hseg0
  have hψlim : Tendsto ψ (𝓝 c₀) (𝓝 z₀) := hψ0 ▸ hψ.continuousAt.tendsto
  have hψnear : ∀ᶠ c in 𝓝 c₀,‖ψ c-z₀‖<r/2 := by
    simpa only [dist_eq_norm] using hψlim.eventually (ball_mem_nhds _ (half_pos hr))
  refine ⟨T,hT,?_⟩
  filter_upwards [hseg,hψnear,show ∀ᶠ c in 𝓝 c₀,c∈ball c₀ η from ball_mem_nhds _ hη] with c hseg' hψ' hc
  intro t ht
  have hseg'' : ∀ s∈Icc T ((d:ℝ)^n*T),‖rayPt χ c u s-ψ c‖<r := by
    intro s hs
    have h := hseg' s hs
    have hn := norm_sub_le (rayPt χ c u s-z₀) (ψ c-z₀)
    rw [sub_sub_sub_cancel_right] at hn
    linarith
  have htrap := trap_actual_periodic_ray hd C hu hn hphase (ht.1.trans_le ht.2) hr hL
    (fun z hz=>hexp c hc z (mem_closedBall.2 ((mem_closedBall.1 hz).trans hrδ))) hseg'' t ht
  have hn := norm_add_le (rayPt χ c u t-ψ c) (ψ c-z₀)
  rw [sub_add_sub_cancel] at hn
  linarith

omit hd C in
/-- The exact secant formula bounds an arbitrary genuine return away from
zero uniformly on a small disk around a noncritical preimage. -/
theorem uniform_secant_lower {c₀ z₀ : ℂ} {m : ℕ}
    (hne : cycleMultiplier d c₀ z₀ m≠0) :
    ∃ L>0,∃ η>0,∃ δ>0,∀ c∈ball c₀ η,∀ z∈closedBall z₀ δ,
      L*‖z-z₀‖≤‖orbitPoint d c z m-orbitPoint d c z₀ m‖ := by
  let L := ‖cycleMultiplier d c₀ z₀ m‖/2
  have hL : 0<L := half_pos (norm_pos_iff.2 hne)
  have hL' : L<‖cycleMultiplier d c₀ z₀ m‖ := by dsimp [L]; have h := norm_pos_iff.2 hne; linarith
  have hcont := (continuous_secant_joint d m).norm
  have hnear : ∀ᶠ p in 𝓝 (c₀,z₀,z₀),L<‖secant d p.1 p.2.1 p.2.2 m‖ :=
    hcont.continuousAt.eventually (lt_mem_nhds (by simpa [secant_diagonal] using hL'))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 hnear
  refine ⟨L,hL,r/2,half_pos hr,r/2,half_pos hr,fun c hc z hz=>?_⟩
  have hc' := mem_ball.1 hc
  have hz' := mem_closedBall.1 hz
  have hp : (c,z,z₀)∈ball (c₀,z₀,z₀) r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_self]
    exact ⟨by linarith,by linarith,hr⟩
  have hS : L<‖secant d c z z₀ m‖ := hball hp
  rw [secant_sub_identity,norm_mul,mul_comm L]
  exact mul_le_mul_of_nonneg_left hS.le (norm_nonneg _)

/-- If the image phase has a persistent tail near w₀ and the chosen
preimage z₀ is noncritical for the m-th iterate, the preceding ray has a
uniform persistent tail as well. The proof is a compact segment plus
a first crossing of a small disk boundary. -/
theorem noncritical_pullback_persistent_tail {c₀ z₀ w₀ u : ℂ}
    (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1) {m : ℕ}
    (hm : orbitPoint d c₀ z₀ m=w₀) (hne : cycleMultiplier d c₀ z₀ m≠0)
    (hland : Tendsto (rayPt χ c₀ u) (𝓝[>] 0) (𝓝 z₀))
    (himage : ∀ ε>0,∃ T>0,∀ᶠ c in 𝓝 c₀,∀ t∈Ioc (greenPotential d c 0) T,
      ‖rayPt χ c (u^(d^m)) t-w₀‖<ε) :
    ∀ ε>0,∃ T>0,∀ᶠ c in 𝓝 c₀,∀ t∈Ioc (greenPotential d c 0) T,‖rayPt χ c u t-z₀‖<ε := by
  intro ε hε
  obtain ⟨L,hL,η,hη,δ,hδ,hexp⟩ := uniform_secant_lower (d:=d) hne
  let r := min δ (ε/2)
  have hr : 0<r := lt_min hδ (half_pos hε)
  have hrδ : r≤δ := min_le_left _ _
  have hrε : r≤ε/2 := min_le_right _ _
  obtain ⟨T₀,hT₀,himg⟩ := himage (L*r/4) (by positivity)
  have hnear0 : ∀ᶠ t in 𝓝[>] (0:ℝ),‖rayPt χ c₀ u t-z₀‖<r/2 := by
    simpa only [dist_eq_norm] using hland.eventually (ball_mem_nhds _ (half_pos hr))
  obtain ⟨s,hs,hsin⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hnear0
  let q : ℝ := (d:ℝ)^m
  have hq : 1≤q := one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hq0 : 0<q := by linarith
  let T := min s (T₀/q)
  have hT : 0<T := lt_min hs (div_pos hT₀ hq0)
  have hTs : T≤s := min_le_left _ _
  have hTq : q*T≤T₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hq0).1 (min_le_right _ _)
  have hseg0 : ∀ t∈Icc T (1*T),‖rayPt χ c₀ u t-z₀‖<r := by
    intro t ht
    have h := hsin ⟨hT.trans_le ht.1,by simpa using ht.2.trans (by simpa using hTs)⟩
    change ‖rayPt χ c₀ u t-z₀‖<r/2 at h
    linarith
  have hseg := uniform_segment hd C hc₀ hu hT hseg0
  have hcont : Continuous (fun c:ℂ=>orbitPoint d c z₀ m) :=
    (continuous_orbitPoint_joint d m).comp (continuous_id.prodMk continuous_const)
  have hcenter : ∀ᶠ c in 𝓝 c₀,‖orbitPoint d c z₀ m-w₀‖<L*r/4 := by
    have h := (hcont.continuousAt (x:=c₀)).tendsto
    rw [hm] at h
    simpa only [dist_eq_norm] using h.eventually (ball_mem_nhds _ (by positivity : 0<L*r/4))
  refine ⟨T,hT,?_⟩
  filter_upwards [himg,hcenter,hseg,show ∀ᶠ c in 𝓝 c₀,c∈ball c₀ η from ball_mem_nhds _ hη] with c himg' hcenter' hseg' hc
  intro t ht
  have hTinside : ‖rayPt χ c u T-z₀‖<r := hseg' T ⟨le_rfl,by simp⟩
  have hin : ‖rayPt χ c u t-z₀‖<r := by
    by_contra! hout
    let U := fun t : ℝ=>‖rayPt χ c u t-z₀‖
    have hU : ContinuousOn U (Icc t T) :=
      ((continuousOn_ray_any C hu).mono (show Icc t T⊆Ioi (greenPotential d c 0) from fun v hv=>ht.1.trans_le hv.1)).sub continuousOn_const |>.norm
    have hconn : IsPreconnected (U '' Icc t T) := isPreconnected_Icc.image _ hU
    obtain ⟨a,ha,he⟩ := hconn.ordConnected.out
      (mem_image_of_mem U (right_mem_Icc.2 ht.2)) (mem_image_of_mem U (left_mem_Icc.2 ht.2))
      (show r∈Icc (U T) (U t) from ⟨hTinside.le,hout⟩)
    have hag : greenPotential d c 0<a := ht.1.trans_le ha.1
    have ha0 := (greenPotential_nonneg d hd c 0).trans_lt hag
    have haq : greenPotential d c 0<q*a := hag.trans_le (by simpa using mul_le_mul_of_nonneg_right hq ha0.le)
    have haqT : q*a≤T₀ := (mul_le_mul_of_nonneg_left ha.2 hq0.le).trans hTq
    have him := himg' (q*a) ⟨haq,haqT⟩
    have hx : rayPt χ c u a∈closedBall z₀ δ := mem_closedBall_iff_norm.2 (he.trans_le hrδ)
    have hex := hexp c hc _ hx
    rw [show ‖rayPt χ c u a-z₀‖=r from he,map_iterate_ray_any hd C hu hag] at hex
    change L*r≤‖rayPt χ c (u^(d^m)) (q*a)-orbitPoint d c z₀ m‖ at hex
    have htriangle := norm_sub_le (rayPt χ c (u^(d^m)) (q*a)-w₀) (orbitPoint d c z₀ m-w₀)
    rw [sub_sub_sub_cancel_right] at htriangle
    linarith [mul_pos hL hr]
  exact hin.trans_le (hrε.trans (by linarith))

end GeneralMultibrot.RepellingRayContinuation
