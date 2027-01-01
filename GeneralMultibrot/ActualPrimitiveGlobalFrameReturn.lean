/-
Global linked-locus compactness, geometric connector (Jaswal, DOI
10.5281/zenodo.25428419, Lemma 4.2(a)): a genuine phase-safe limiting
physical return frame, with the limiting full trapped core on a
compact interior part, gives a MarkedReturnData for the ORIGINAL
polynomial. No Weak corridor, preassigned chart, copy membership,
or boundary distance between distinct phases is assumed.

Use a smaller analytic source disk and the corresponding d-th-power
target disk to obtain the LittleReturn proper frontier directly.
-/
module
public import GeneralMultibrot.ActualPrimitiveRawMovingReturn
public import GeneralMultibrot.ActualPrimitiveOriginalPhaseLimits
public import GeneralMultibrot.ActualLittleFillProperties
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveRawMovingReturn
open GeneralMultibrot.ActualPrimitiveOriginalPhaseLimits
open GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitiveGlobalFrameReturn
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- The full survivor of the limiting physical source equals the
little fill of the smaller actual marked return. Only strict
interior containment of that survivor is needed. -/
theorem actual_global_frame_gives_marked_primitive_return
    {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}{V:Set ℂ}
    (hV:IsOpen V)(T:DiskCoordinates V (orbitPoint d c 0 p))
    {f:ℂ→ℂ}(hf:DifferentiableOn ℂ f (ball (0:ℂ) 1))
    (hfi:InjOn f (ball (0:ℂ) 1))(hf0:f 0=0)
    (hMap:MapsTo f (ball (0:ℂ) 1) V)
    {ρ r₀ s:ℝ}(hρ:0<ρ)(hs:0<s)(hs1:s<1)(hρs:ρ<s^d)
    (hr₀:0≤r₀)(hr₀s:r₀<s)
    (hInner:∀w∈ball (0:ℂ) 1,‖T.ψ (f w)‖<ρ)
    {ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀w∈ball (0:ℂ) 1,orbitPoint d c (f w) p=T.φ (ω*w^d))
    (hPhase:∀i,0 < i → i<p→Disjoint ((criticalIter d c)^[i] '' (f '' ball (0:ℂ) 1)) V)
    {K:Set ℂ}
    (hCore:K={z:ℂ|∀k:ℕ,(((criticalIter d c)^[p])^[k]) z∈f '' ball (0:ℂ) 1})
    (h0:(0:ℂ)∈K)(hCompactRoom:K⊆f ''closedBall (0:ℂ) r₀):
    ∃R:MarkedReturnData d p c,littleFill R.L=K∧
      R.L.V=T.φ ''ball (0:ℂ) (s^d)∧R.L.U⊆f ''ball (0:ℂ) 1∧c∈multibrotSet d∧
      (∀ i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L)):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  let m:ℂ→ℂ:=fun w=>T.ψ (f ((s:ℂ)*w))
  let r:ℝ:=1/s
  have hR:1<r:=by dsimp[r];exact (lt_div_iff₀ hs).2 (by simpa using hs1)
  have hS0:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  have hMass:MapsTo (fun w:ℂ=>(s:ℂ)*w) (ball (0:ℂ) r) (ball (0:ℂ) 1):=by
    intro w hw
    rw[mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
    rw[mul_comm]
    exact (lt_div_iff₀ hs).1 (by simpa[r] using (mem_ball_zero_iff.1 hw))
  have hMTo:MapsTo (fun w:ℂ=>f ((s:ℂ)*w)) (ball 0 r) V:=hMap.comp hMass
  have hMd:DifferentiableOn ℂ m (ball (0:ℂ) r):=
    T.ψd.comp (hf.comp ((differentiableOn_const _).mul differentiableOn_id) hMass) hMTo
  have hMi:InjOn m (ball (0:ℂ) r):=by
    intro x hx y hy he
    exact mul_left_cancel₀ hS0 (hfi (hMass hx) (hMass hy)
      (T.ψb.injOn (hMTo hx) (hMTo hy) he))
  have hLam:∀w∈ball (0:ℂ) r,T.φ (m w)=f ((s:ℂ)*w):=by
    intro w hw
    exact T.left _ (hMTo hw)
  have hm0:T.φ (m 0)=0:=by
    rw[hLam 0 (mem_ball_self (one_pos.trans hR)),mul_zero,hf0]
  have hMb:MapsTo m (ball (0:ℂ) r) (ball 0 ρ):=fun w hw=>
    mem_ball_zero_iff.2 (hInner ((s:ℂ)*w) (hMass hw))
  have hPow':∀w∈closedBall (0:ℂ) 1,
      orbitPoint d c (T.φ (m w)) p=T.φ (ω*((s:ℂ)*w)^d):=by
    intro w hw
    have hw':w∈ball (0:ℂ) r:=closedBall_subset_ball hR hw
    rw[hLam w hw']
    exact hPow ((s:ℂ)*w) (hMass hw')
  have h0V:(0:ℂ)∈V:=hf0 ▸ hMap (mem_ball_self one_pos)
  have hSkip:∀w∈ball (0:ℂ) 1,∀i:ℕ,0 < i → i<p→
      orbitPoint d c (T.φ (m w)) i≠0:=by
    intro w hw i hi hip he
    have hw':w∈ball (0:ℂ) r:=ball_subset_ball hR.le hw
    rw[hLam w hw'] at he
    exact disjoint_left.1 (hPhase i hi hip) ⟨f ((s:ℂ)*w),
      ⟨(s:ℂ)*w,hMass hw',rfl⟩,he⟩ h0V
  obtain ⟨L,hU,hV',hU0,hComponent,hVc,hVb,hVf,hSkip'⟩:=
    actual_raw_moving_physical_return hd hp hV T hR hρ hs hs1 hρs
      hω hMd hMi hMb hm0 hPow' hSkip
  have hUsub:L.U⊆f ''ball (0:ℂ) 1:=by
    rw[hU]
    rintro _ ⟨w,hw,rfl⟩
    have hw':w∈ball (0:ℂ) r:=ball_subset_ball hR.le hw
    exact ⟨(s:ℂ)*w,hMass hw',(hLam w hw').symm⟩
  have hKU:K⊆L.U:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hCompactRoom hz
    have hwDiv:w/(s:ℂ)∈ball (0:ℂ) 1:=by
      rw[mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le]
      exact (div_lt_one hs).2 ((mem_closedBall_zero_iff.1 hw).trans_lt hr₀s)
    have hEq:(s:ℂ)*(w/(s:ℂ))=w:=by field_simp
    rw[hU]
    refine ⟨w/(s:ℂ),hwDiv,?_⟩
    rw[Function.comp_apply,hLam _ (ball_subset_ball hR.le hwDiv),hEq]
  have hFill:littleFill L=K:=by
    ext z
    constructor
    · intro hz
      rw[hCore]
      exact fun k=>hUsub (hz k)
    · intro hz k
      apply hKU
      rw[hCore] at hz ⊢
      intro j
      change F^[j] (F^[k] z)∈f ''ball (0:ℂ) 1
      rw[←iterate_add_apply]
      exact hz (j+k)
  have hL0:(0:ℂ)∈littleFill L:=hFill.symm ▸ h0
  let R:MarkedReturnData d p c:=⟨L,hComponent,hVc,hVb,hVf,hSkip',hL0⟩
  have hM:c∈multibrotSet d:=(mem_multibrotSet_iff_zero_mem_filled d c).2
    (littleCycle_subset_filled hp L (mem_littleCycle.2 ⟨0,hp,0,hL0,rfl⟩))
  have hVsub:L.V⊆V:=by
    rw[hV']
    rintro _ ⟨z,hz,rfl⟩
    exact T.φb.mapsTo (ball_subset_ball (pow_le_one₀ hs.le hs1.le) hz)
  have hAvoid:∀i,0 < i → i<p→Disjoint ((criticalIter d c)^[i] '' L.U) L.V:=
    fun i hi hip=>(hPhase i hi hip).mono (image_mono hUsub) hVsub
  refine ⟨R,hFill,hV',hUsub,hM,?_⟩
  intro i hi j hj hij
  exact (actual_pairwise_primitive_phases_from_target_avoidance L.maps hAvoid i hi j hj hij).mono
    (image_mono (littleFill_subset_U L)) (image_mono (littleFill_subset_U L))

end GeneralMultibrot.ActualPrimitiveGlobalFrameReturn
