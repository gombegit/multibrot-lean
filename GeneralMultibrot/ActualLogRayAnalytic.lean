/- Private GeneralMultibrot research development.
Holomorphic dependence of actual dynamical ray points across moving
parameters and logarithmic depths. No MLC assumptions.
-/
module
public import GeneralMultibrot.LogRayMovingSlope

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.LogRayMovingSlope
namespace GeneralMultibrot.ActualLogRayAnalytic
set_option maxHeartbeats 700000

theorem open_actual_dynamicalDomain {d : ℕ} (hd : 2≤d) :
    IsOpen (dynamicalDomain d) := by
  have h0 : Continuous (fun p : ℂ × ℂ=>greenPotential d p.1 0) :=
    (continuous_greenPotential d hd).comp (continuous_fst.prodMk continuous_const)
  exact isOpen_lt h0 (continuous_greenPotential d hd)

/-- True logarithmic dynamical Böttcher inverse is holomorphic along
every holomorphic family of parameters and depths lying above the
critical Green potential. -/
theorem logRay_differentiableOn {d : ℕ} (hd : 2≤d) {S : Set ℂ}
    (hS : IsOpen S) {c ζ : ℂ → ℂ}
    (hc : DifferentiableOn ℂ c S) (hζ : DifferentiableOn ℂ ζ S)
    (hdom : ∀ x∈S,greenPotential d (c x) 0<(ζ x).re) :
    DifferentiableOn ℂ (fun x=>logRay d hd (c x) (ζ x)) S := by
  let F : ℂ × ℂ → ℂ := fun p=>globalPhi d hd p.1 p.2
  let z : ℂ → ℂ := fun x=>logRay d hd (c x) (ζ x)
  let w : ℂ → ℂ := fun x=>Complex.exp (ζ x)
  have hround : ∀ x∈S,(c x,w x)∈dynamicalRound d := by
    intro x hx
    change Real.exp (greenPotential d (c x) 0)<‖Complex.exp (ζ x)‖
    rw [Complex.norm_exp]
    exact Real.exp_lt_exp.mpr (hdom x hx)
  have hχ : ContinuousOn z S :=
    (globalChart d hd).chi_cont.comp
      (hc.continuousOn.prodMk hζ.continuousOn.cexp) hround
  have hFz : ∀ x∈S,F (c x,z x)=w x := fun x hx=>logRay_coordinate hd (hdom x hx)
  intro a ha
  have hza := logRay_domain hd (hdom a ha)
  have hD : (c a,z a)∈dynamicalDomain d := hza
  have hDn := (open_actual_dynamicalDomain hd).mem_nhds hD
  obtain ⟨r,hr,hrD⟩ := Metric.mem_nhds_iff.1 hDn
  have hrr : closedBall (c a) (r/2) ×ˢ closedBall (z a) (r/2)⊆dynamicalDomain d := by
    rw [closedBall_prod_same]
    exact (closedBall_subset_ball (by linarith)).trans hrD
  have hslice : ∀ b∈closedBall (c a) (r/2),
      DifferentiableOn ℂ (fun y=>F (b,y)) (ball (z a) (r/2)) := by
    intro b hb
    change DifferentiableOn ℂ (globalPhi d hd b) (ball (z a) (r/2))
    refine (differentiableOn_globalPhi d hd b).mono ?_
    intro y hy
    have hm : (b,y)∈closedBall (c a) (r/2) ×ˢ closedBall (z a) (r/2) := ⟨hb,ball_subset_closedBall hy⟩
    have hmD : (b,y) ∈ dynamicalDomain d := hrr hm
    change greenPotential d b 0 < greenPotential d b y
    change greenPotential d b 0 < greenPotential d b y at hmD
    exact hmD
  have hca := hc.continuousOn.continuousAt (hS.mem_nhds ha)
  have hza' := hχ.continuousAt (hS.mem_nhds ha)
  have hwa : DifferentiableAt ℂ w a := (hζ.cexp).differentiableAt (hS.mem_nhds ha)
  have hcaNear : ∀ᶠ x in 𝓝 a,c x∈ball (c a) (r/2) :=
    hca.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  obtain ⟨s,hs,hsS⟩ := Metric.mem_nhds_iff.1 (hcaNear.and (hS.mem_nhds ha))
  have hfixedOn : DifferentiableOn ℂ (fun x=>F (c x,z a)) (ball a s) := by
    change DifferentiableOn ℂ (fun x=>globalPhi d hd (c x) (z a)) (ball a s)
    refine (globalChart d hd).holo (c := c) (z := fun _=>z a) isOpen_ball (hc.mono fun x hx=>(hsS hx).2)
      (differentiableOn_const (z a)) ?_
    intro x hx
    have hm : (c x,z a)∈closedBall (c a) (r/2) ×ˢ closedBall (z a) (r/2) := ⟨ball_subset_closedBall (hsS hx).1,mem_closedBall_self (by positivity)⟩
    exact hrr hm
  have hinj : InjOn (fun y=>F (c a,y)) (ball (z a) (r/2)) := by
    intro u hu v hv he
    have huD : (c a,u)∈dynamicalDomain d :=
      hrr (show (c a,u)∈closedBall (c a) (r/2) ×ˢ closedBall (z a) (r/2) from ⟨mem_closedBall_self (by positivity),ball_subset_closedBall hu⟩)
    have hvD : (c a,v)∈dynamicalDomain d :=
      hrr (show (c a,v)∈closedBall (c a) (r/2) ×ˢ closedBall (z a) (r/2) from ⟨mem_closedBall_self (by positivity),ball_subset_closedBall hv⟩)
    have huI := (globalChart d hd).chi_phi (c a,u) huD
    have hvI := (globalChart d hd).chi_phi (c a,v) hvD
    change globalChi d hd (c a) (F (c a,u))=u at huI
    change globalChi d hd (c a) (F (c a,v))=v at hvI
    change F (c a,u)=F (c a,v) at he
    rw [←huI,←hvI,he]
  have hne : deriv (fun y=>F (c a,y)) (z a)≠0 := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball
    (hslice (c a) (mem_closedBall_self (by positivity))) hinj
    (mem_ball_self (by positivity))
  have hInv : ∀ᶠ x in 𝓝 a,F (c x,z x)=w x := by
    filter_upwards [hS.mem_nhds ha] with x hx
    exact hFz x hx
  exact (inverse_curve_hasDerivAt (F := F) (c := c) (z := z) (w := w) (a := a) (by positivity : 0<r/2)
    ((globalChart d hd).phi_cont.mono hrr) hslice hca hza' hwa
    (hfixedOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hs)))
    (hFz a ha) hInv hne).differentiableWithinAt

theorem logRay_analyticAt_of_analyticOn {d : ℕ} (hd : 2≤d) {S : Set ℂ}
    (hS : IsOpen S) {c ζ : ℂ → ℂ}
    (hc : DifferentiableOn ℂ c S) (hζ : DifferentiableOn ℂ ζ S)
    (hdom : ∀ x∈S,greenPotential d (c x) 0<(ζ x).re) {a : ℂ} (ha : a∈S) :
    AnalyticAt ℂ (fun x=>logRay d hd (c x) (ζ x)) a :=
  (logRay_differentiableOn hd hS hc hζ hdom).analyticAt (hS.mem_nhds ha)

end GeneralMultibrot.ActualLogRayAnalytic
