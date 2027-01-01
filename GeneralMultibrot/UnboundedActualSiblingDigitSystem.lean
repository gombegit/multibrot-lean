/- Actual ordered-side endpoint codes and directed neighboring digits
from the center slit. The orientations are kept explicit. -/
module
public import GeneralMultibrot.UnboundedActualSiblingEndpointCode
public import GeneralMultibrot.UnboundedActualSiblingExternalCode
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingDigitSystem
open UnboundedActualSiblingSlit UnboundedActualSiblingSlitBranches
open UnboundedActualSiblingExternalCode UnboundedActualSiblingBranchResidue
open UnboundedActualSiblingEndpointCode
open CenterPhaseDynamics CenterPhaseJordan CenterContactDynamics
open ActualDynamicalRayOrder ActualDynamicalRaySectors ActualDynamicalSectorSeparation
open ActualRayStripPullback ActualCoLandingPeriod ActualLogRayDepth PrimitiveHullInversion
open UnboundedActualCenterWind (centerMarks)
set_option maxHeartbeats 2500000

/-- An actual center digit system over its literal characteristic slit.
The integers are obtained by true analytic continuation. -/
structure Digits (d n:ℕ) (hd:2≤d) (c:ℂ) (G:MarkedPhaseFamily d n c)
    (A B:ℝ) where
  Ω:Set ℂ
  openΩ:IsOpen Ω
  simply:IsSimplyConnected Ω
  preconn:IsPreconnected Ω
  avoid:Disjoint Ω (centerMarks d c)
  inner:∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,G.H 1 ((r:ℂ)*phaseAngle t)∈Ω
  outer:exteriorSector hd c A B⊆Ω
  g:Fin d→ℂ→ℂ
  a:Fin d→ℤ
  holo:∀ j,DifferentiableOn ℂ (g j) Ω
  maps:∀ j,MapsTo (g j) Ω Ω
  ret:∀ j,∀ w∈Ω,(criticalIter d c)^[n] (g j w)=w
  internal:∀ j,∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,
    g j (G.H 1 (((r^d:ℝ):ℂ)*phaseAngle t))=
      G.H 1 ((r:ℂ)*phaseAngle (((j.val:ℝ)+t)/d))
  external:∀ j,∀ s>0,∀ θ∈Ioo A B,
    g j (physicalStrip hd c (s,θ))=
      physicalStrip hd c (s/(d:ℝ)^n,(a j+θ)/(d:ℝ)^n)
  ext_maps:∀ j,∀ θ∈Ioo A B,(a j+θ)/(d:ℝ)^n∈Ioo A B

/-- All literal center digits exist simultaneously for the actual
characteristic sector. No finite tuning description is assumed. -/
theorem actual_slit_digits {d n:ℕ} {c:ℂ} (hd:2≤d) (hn:2≤n)
    (hc:IsCenter d c n) (G:MarkedPhaseFamily d n c)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hSector:phaseFatou d c 1⊆connectedComponentIn
      (actualClosedRay hd c A (G.H 1 1)∪actualClosedRay hd c B (G.H 1 1))ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hOnly:∀ z∈centerMarks d c,z∈connectedComponentIn
      (actualClosedRay hd c A (G.H 1 1)∪actualClosedRay hd c B (G.H 1 1))ᶜ
      (physicalStrip hd c (1,(A+B)/2))→z=c) :
    Nonempty (Digits d n hd c G A B) := by
  obtain ⟨Ω,hΩo,hΩsim,hNo,hInner,hExt,⟨x,hΩ⟩,hΩS⟩:=
    actual_sibling_slit hd hn hc G hAB hB1 hA hB hSector hOnly
  let Cut:=(actualClosedRay hd c A (G.H 1 1)∪actualClosedRay hd c B (G.H 1 1))∪
      ((fun r:ℝ=>G.H 1 (r:ℂ)) '' Icc 0 1)
  have hΩpre:IsPreconnected Ω:=hΩ.symm ▸ isPreconnected_connectedComponentIn
  rw [←phaseAngle_pow,Nat.cast_pow] at hAP hBP
  obtain ⟨a,ha⟩:=phaseAngle_eq_iff.1 hAP
  obtain ⟨b,hb⟩:=phaseAngle_eq_iff.1 hBP
  have hCut := characteristic_cut_return hd hn hc G a b ha hb
  have hOne (j:Fin d):∃ g:ℂ→ℂ,∃ a:ℤ,
      DifferentiableOn ℂ g Ω ∧ MapsTo g Ω Ω ∧ (∀ w∈Ω,(criticalIter d c)^[n] (g w)=w) ∧
      (∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,
        g (G.H 1 (((r^d:ℝ):ℂ)*phaseAngle t))=
          G.H 1 ((r:ℂ)*phaseAngle (((j.val:ℝ)+t)/d))) ∧
      (∀ s>0,∀ θ∈Ioo A B,
        g (physicalStrip hd c (s,θ))=
          physicalStrip hd c (s/(d:ℝ)^n,(a+θ)/(d:ℝ)^n)) ∧
      (∀ θ∈Ioo A B,(a+θ)/(d:ℝ)^n∈Ioo A B) := by
    obtain ⟨g,hGc,hGd,hEq,hIn⟩:=actual_slit_branch_internal hd hn hc G hΩo hΩsim hNo hInner j.val j.isLt
    let w:=G.H 1 (((1/2:ℝ)^d:ℝ)*phaseAngle (1/2))
    have hd0:(0:ℝ)<d:=by exact_mod_cast (show 0<d by omega)
    have hjR:(j.val:ℝ)+1≤d:=by exact_mod_cast j.isLt
    have hw:w∈Ω:=hInner _ ⟨pow_pos (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩ _ (by norm_num)
    have hgw:g w∈Ω:=by
      change g (G.H 1 (((((1/2:ℝ)^d):ℝ):ℂ)*phaseAngle (1/2)))∈Ω
      rw [hIn _ (by norm_num) _ (by norm_num)]
      apply hInner _ (by norm_num)
      exact ⟨by positivity,(div_lt_one hd0).2 (by linarith)⟩
    have hGm:=slit_inverse_mapsTo (Cut:=Cut) hΩ hw hCut hGc hEq hgw
    obtain ⟨a,hOut,hAm⟩:=actual_slit_branch_external hd hc.mem_multibrotSet hAB hB1 hA hB hNo hExt hΩS hGc hGm hEq
    exact ⟨g,a,hGd,hGm,hEq,hIn,hOut,hAm⟩
  choose g a hGd hGm hEq hIn hOut hAm using hOne
  exact ⟨⟨Ω,hΩo,hΩsim,hΩpre,hNo,hInner,hExt,g,a,hGd,hGm,hEq,hIn,hOut,hAm⟩⟩

/-- Fixed exterior angle of each true center digit lies in the closed
characteristic interval, by its actual affine external action. -/
theorem Digits.closed_angle {d n:ℕ} {hd:2≤d} {c:ℂ}
    {G:MarkedPhaseFamily d n c} {A B:ℝ} (hn:0<n) (hAB:A<B)
    (D:Digits d n hd c G A B) (j:Fin d):
    (D.a j:ℝ)/((d:ℝ)^n-1)∈Icc A B := by
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hP:1<(d:ℝ)^n:=one_lt_pow₀ hdR hn.ne'
  let f:=fun θ:ℝ=>(D.a j+θ)/(d:ℝ)^n
  have hf:Continuous f:=by fun_prop
  have hAL : A≤f A := by
    have h:=hf.continuousAt.tendsto (x:=A) |>.mono_left (show 𝓝[>] A≤𝓝 A from nhdsWithin_le_nhds)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    filter_upwards [self_mem_nhdsWithin (s:=Ioi A),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hAB)] with θ hθ hθ'
    exact (D.ext_maps j θ ⟨hθ,hθ'⟩).1.le
  have hBL : f B≤B := by
    have h:=hf.continuousAt.tendsto (x:=B) |>.mono_left (show 𝓝[<] B≤𝓝 B from nhdsWithin_le_nhds)
    apply le_of_tendsto_of_tendsto h tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin (s:=Iio B),mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hAB)] with θ hθ hθ'
    exact (D.ext_maps j θ ⟨hθ',hθ⟩).2.le
  dsimp [f] at hAL hBL
  have he0:0<(d:ℝ)^n:=zero_lt_one.trans hP
  refine ⟨(le_div_iff₀ (by linarith)).2 ?_,(div_le_iff₀ (by linarith)).2 ?_⟩
  · linarith [(le_div_iff₀ he0).1 hAL]
  · linarith [(div_le_iff₀ he0).1 hBL]

/-- A true internal endpoint digit must have one of the literal
external characteristic endpoint codes; an interior fixed angle
would land at the forbidden interior ray of the shared mark. -/
theorem Digits.endpoint {d n:ℕ} {hd:2≤d} {c:ℂ}
    {G:MarkedPhaseFamily d n c} {A B:ℝ} (hn:2≤n) (hAB:A<B)
    (hc:IsCenter d c n) (D:Digits d n hd c G A B)
    (hNo:∀ θ∈Ioo A B,¬Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (j:Fin d) (hj:j.val=0∨j.val=d-1) :
    (D.a j:ℝ)/((d:ℝ)^n-1)=A∨(D.a j:ℝ)/((d:ℝ)^n-1)=B := by
  have hC:=D.closed_angle (by omega) hAB j
  by_contra! h
  have hγ:(D.a j:ℝ)/((d:ℝ)^n-1)∈Ioo A B:=⟨lt_of_le_of_ne hC.1 h.1.symm,lt_of_le_of_ne hC.2 h.2⟩
  have hL:=actual_branch_fixed_angle_landing hd hn hc G D.openΩ D.preconn D.inner D.outer
    (D.holo j) (D.maps j) (D.ret j) j.val j.isLt (D.internal j) (D.a j) (D.external j) hγ
  have hφ:phaseAngle ((j.val:ℝ)/((d:ℝ)-1))=1:=by
    rcases hj with hj|hj
    · simp [hj,phaseAngle]
    · have hD:(d:ℝ)-1≠0:=by exact_mod_cast (show (d:ℤ)-1≠0 by omega)
      rw [hj,Nat.cast_sub (by omega),Nat.cast_one,div_self hD]
      simpa [phaseAngle] using phaseAngle_add_int 0 1
  exact hNo _ hγ (by rwa [hφ] at hL)

end GeneralMultibrot.UnboundedActualSiblingDigitSystem
