/- All-repelling actual polynomial dynamics have no periodic bounded
Fatou component. The local argument uses only the disk escape theorem,
actual compact Koebe geometry, and the finite repelling fixed-set
obstruction. No Sullivan or complete Fatou classification is assumed
in this local statement. -/
module
public import GeneralMultibrot.ActualAKLSDiskEscape
public import GeneralMultibrot.ActualAKLSConformalStep
public import GeneralMultibrot.ActualAKLSAsymptoticOrbit
public import GeneralMultibrot.UnboundedArcDerivativeSum
public import GeneralMultibrot.RigidityNoWandering
public import GeneralMultibrot.RepellingLandingMotion
public import GeneralMultibrot.FatouComponentCover

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualAKLSDiskEscape GeneralMultibrot.ActualAKLSConformalStep
open GeneralMultibrot.ActualAKLSAsymptoticOrbit
open GeneralMultibrot.UnboundedCenterPick
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.RigidityNoWandering
namespace GeneralMultibrot.ActualAKLSNoPeriodicFatou
set_option maxHeartbeats 3200000

/-- No actual bounded simply connected invariant open domain can
exist under a positive iterate whose fixed points are all repelling. -/
theorem actual_no_periodic_bounded_domain {d n:ℕ}(hd:2 ≤ d)(hn:0 < n)
    {c:ℂ}(hc:c∈RepellingInfinite d)
    {U:Set ℂ}(hU:IsOpen U)(hUs:IsSimplyConnected U)(hUb:Bornology.IsBounded U)
    {z:ℂ}(hz:z∈U)
    (hMap:MapsTo ((criticalIter d c)^[n]) U U):False:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  have hF:Differentiable ℂ F:=LittleCycleDynamics.iterate_holo d c n
  obtain ⟨D⟩:=actual_disk_coordinates hU hUs hUb hz
  let B:ℂ→ℂ:=fun w=>D.ψ (F (D.φ w))
  have hB:DifferentiableOn ℂ B (ball 0 1):=
    D.ψd.comp (hF.differentiableOn.comp D.φd (mapsTo_univ _ _)) (hMap.comp D.φb.mapsTo)
  have hBm:MapsTo B (ball (0:ℂ) 1) (ball 0 1):=D.ψb.mapsTo.comp (hMap.comp D.φb.mapsTo)
  have hRep(p:ℂ)(hp:F p=p):1<‖deriv F p‖:=by
    rw [show deriv F p=cycleMultiplier d c p n from deriv_iterate_eq_cycleMultiplier _ _ _ _]
    exact hc.2.1 p n ⟨hn,hp⟩
  have hNoFix:∀w∈ball (0:ℂ) 1,B w≠w:=by
    intro w hw he
    let y:=D.φ w
    have hy:y∈U:=D.φb.mapsTo hw
    have hyF:F y=y:=by
      apply D.ψb.injOn (hMap hy) hy
      rw [show D.ψ (F y)=B w from rfl,he,D.right w hw]
    have hDerφ:HasDerivAt D.φ (deriv D.φ w) w:=(D.φd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hDerψ:HasDerivAt D.ψ (deriv D.ψ y) y:=(D.ψd.differentiableAt (hU.mem_nhds hy)).hasDerivAt
    have hOne:deriv D.ψ y*deriv D.φ w=1:=by
      have h:HasDerivAt (D.ψ∘D.φ) (deriv D.ψ y*deriv D.φ w) w:=hDerψ.comp w hDerφ
      have hE:D.ψ∘D.φ=ᶠ[𝓝 w] id:=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) (fun v hv=>D.right v hv)
      exact (h.congr_of_eventuallyEq hE.symm).unique (hasDerivAt_id w)
    have hDψ:HasDerivAt D.ψ (deriv D.ψ y) (F y):=by rw [hyF]; exact hDerψ
    have hBder:deriv B w=deriv F y:=by
      have h:=hDψ.comp w (((hF y).hasDerivAt).comp w hDerφ)
      have he':deriv D.ψ y*(deriv F y*deriv D.φ w)=deriv F y:=by
        calc _=deriv F y*(deriv D.ψ y*deriv D.φ w):=by ring
             _=_:=by rw [hOne,mul_one]
      rw [←he']
      exact h.deriv
    have hSP:=GeneralMultibrot.UnboundedArcDerivativeSum.pick_deriv hB
      (fun v hv=>(mem_ball_zero_iff.1 (hBm (mem_ball_zero_iff.2 hv))).le) (mem_ball_zero_iff.1 hw)
    rw [he,hBder] at hSP
    have hpos:0 < 1-‖w‖^2:=pos (mem_ball_zero_iff.1 hw)
    exact not_le_of_gt (hRep y hyF) (by
      apply le_of_mul_le_mul_right _ hpos
      simpa only [one_mul] using hSP)
  let w:ℕ→ℂ:=fun j=>B^[j] 0
  have hw(j:ℕ):‖w j‖ < 1:=mem_ball_zero_iff.1 ((hBm.iterate j) (mem_ball_self one_pos))
  have hStep(j:ℕ):w (j+1)=B (w j):=iterate_succ_apply' B j 0
  have hEscape:Tendsto (fun j=>‖w j‖) atTop (𝓝 1):=
    actual_fixedPointFree_disk_escape hB hBm hNoFix (mem_ball_self one_pos)
  let κ:=‖φ (w 0) (w 1)‖
  have hκ0:0≤κ:=norm_nonneg _
  have hκ:κ<1:=φ_lt (hw 0) (hw 1)
  have hPD(j:ℕ):‖φ (w j) (w (j+1))‖≤κ:=by
    induction j with
    | zero=>rfl
    | succ j ih=>
      have h:=φ_le hB (fun v hv=>mem_ball_zero_iff.1 (hBm (mem_ball_zero_iff.2 hv))) (hw (j+1)) (hw j)
      have h' : ‖φ (w (j+1)) (w (j+1+1))‖ ≤ ‖φ (w j) (w (j+1))‖:=by
        simpa only [←hStep j,←hStep (j+1)] using h
      exact h'.trans ih
  let x:ℕ→ℂ:=fun j=>D.φ (w j)
  have hx(j:ℕ):x j∈U:=D.φb.mapsTo (mem_ball_zero_iff.2 (hw j))
  have hxStep(j:ℕ):x (j+1)=F (x j):=by
    change D.φ (w (j+1))=F (D.φ (w j))
    rw [hStep]
    exact D.left _ (hMap (hx j))
  have hxNo(j:ℕ):F (x j)≠x j:=by
    intro he
    apply hNoFix (w j) (mem_ball_zero_iff.2 (hw j))
    change D.ψ (F (x j))=w j
    rw [he]
    exact D.right _ (mem_ball_zero_iff.2 (hw j))
  have hSmall:=actual_conformal_disk_bounded_steps_shrink hU hUb D hw hEscape hκ0 hκ hPD
  exact actual_repelling_return_no_asymptotic_orbit hd hn hRep hUb.isCompact_closure
    (fun j=>subset_closure (hx j)) hxStep hxNo hSmall

/-- Genuine boundary no-wandering now implies all-repelling boundary
parameters have EMPTY filled-set interior. -/
theorem actual_repellingInfinite_boundary_no_interior {d:ℕ}(hd:2≤d)
    {c:ℂ}(hc:c∈RepellingInfinite d)(hB:c∈frontier (multibrotSet d)):
    interior (filledJuliaSet d c)=∅:=by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨i,j,hij,he⟩:=actual_fatou_component_eventually_periodic hd hB hz
  let w:=(criticalIter d c)^[i] z
  let U:=fatouComponent d c w
  let n:=j-i
  have hw:w∈interior (filledJuliaSet d c):=iterate_interior_filled hd hz i
  have hwU:w∈U:=mem_connectedComponentIn hw
  have hU:IsOpen U:=fatouComponent_isOpen d c w
  have hUK:U⊆filledJuliaSet d c:=(connectedComponentIn_subset _ _).trans interior_subset
  have hUb:Bornology.IsBounded U:=(isCompact_filledJuliaSet hd c).isBounded.subset hUK
  have hUs:=actual_full_target_simplyConnected hU isPreconnected_connectedComponentIn hUb
    (fatouComponent_compl_preconnected hd c w) ⟨w,hwU⟩
  have hIm:((criticalIter d c)^[n]) '' U=U:=by
    rw [iterate_image_fatouComponent hd hw n]
    change fatouComponent d c ((criticalIter d c)^[n] ((criticalIter d c)^[i] z))=_
    rw [←Function.iterate_add_apply,show n+i=j by dsimp [n];omega]
    exact he.symm
  exact actual_no_periodic_bounded_domain hd (by dsimp [n];omega) hc hU hUs hUb hwU
    (fun v hv=>hIm ▸ mem_image_of_mem _ hv)

end GeneralMultibrot.ActualAKLSNoPeriodicFatou
