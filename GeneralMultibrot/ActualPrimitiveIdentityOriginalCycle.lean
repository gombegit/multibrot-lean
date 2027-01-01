/- Embed a genuine original primitive return as a zero correction.
The normalized radius of the initial phase-safe source may be
arbitrary: the subsequent measured funnel constructs uniform
collars rather than preserving that radius. -/
module
public import GeneralMultibrot.ActualPrimitiveExactCycleWitness
public import GeneralMultibrot.ActualPrimitivePhaseSafeOriginalShrink
public import GeneralMultibrot.ActualLittleFillProperties
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveExactCycleWitness
open GeneralMultibrot.ActualPrimitiveOriginalSeedRoom
open GeneralMultibrot.ActualPrimitivePhaseSafeOriginalShrink
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualLittlePhaseHomeomorph
namespace GeneralMultibrot.ActualPrimitiveIdentityOriginalCycle
set_option maxHeartbeats 3000000

theorem actual_marked_little_fill_root_invariant {d p:ℕ}(hp:0<p){c:ℂ}
    (R:MarkedReturnData d p c){ω:ℂ}(hω:ω^d=1):
    ∀z∈littleFill R.L,ω*z∈littleFill R.L:=by
  let f:=criticalIter d c
  let F:=f^[p]
  have hEq(z:ℂ):F (ω*z)=F z:=by
    have he:f (ω*z)=f z:=by
      change (ω*z)^d+c=z^d+c
      rw[mul_pow,hω,one_mul]
    unfold F
    rw[show p=(p-1)+1 by omega,iterate_succ_apply,iterate_succ_apply,he]
  have hU:MapsTo (fun z:ℂ=>ω*z) R.L.U R.L.U:=by
    have hK:IsPreconnected R.L.U:=R.component ▸ isPreconnected_connectedComponentIn
    have h0:(0:ℂ)∈R.L.U:=littleFill_subset_U R.L R.zero
    have h0Im:(0:ℂ)∈(fun z:ℂ=>ω*z) ''R.L.U:=⟨0,h0,by simp⟩
    have hPre:(fun z:ℂ=>ω*z) ''R.L.U⊆F⁻¹'R.L.V:=by
      rintro _ ⟨z,hz,rfl⟩;change F (ω*z)∈R.L.V
      rw[hEq];exact R.L.maps hz
    have hC:=(hK.image (fun z:ℂ=>ω*z) (continuous_const.mul continuous_id).continuousOn).subset_connectedComponentIn h0Im hPre
    exact fun z hz=>R.component.symm ▸ hC (mem_image_of_mem _ hz)
  intro z hz j
  cases j with
  |zero=>simpa using hU (littleFill_subset_U R.L hz)
  |succ j=>
    change F^[j+1] (ω*z) ∈ R.L.U
    rw[iterate_succ_apply,hEq];exact hz (j+1)

/-- All phase-safe original returns fit the corrected-cycle machinery
with literally identity φ and empty correction support. The fill
is kept unchanged when the initial pointwise small source is chosen. -/
theorem actual_primitive_original_identity_cycle {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (R:MarkedReturnData d p c)
    (hSep:∀i:ℕ,0 < i → i<p→Disjoint (littleFill R.L) ((criticalIter d c)^[i] ''littleFill R.L))
    {b e:ℝ}(he:0≤e)(he1:e<1):
    ∃D:AdmissibleSource d p c,∃T:ActualCycle d p c D 1 (littleFill R.L) b e,
      T.φ=Homeomorph.refl ℂ∧T.Q=(fun _=>0)∧T.C=∅:=by
  obtain ⟨R',hFill,_,hPhase⟩:=actual_phase_safe_original_shrink hd hp R hSep isOpen_univ (subset_univ _)
  let D:=originalAdmissible R' hPhase
  obtain ⟨hK,hConn,hFull,hNon⟩:=actual_little_fill_geometry hd hp R.L R.component R.bounded R.full R.skip R.zero
  have hIn:(fun z:ℂ=>(1:ℂ)*z) ''littleFill R.L⊆D.E:=by
    change (fun z:ℂ=>(1:ℂ)*z) ''littleFill R.L⊆R'.L.U
    simpa using (hFill ▸ littleFill_subset_U R'.L : littleFill R.L⊆R'.L.U)
  have hRet:((criticalIter d c∘(Homeomorph.refl ℂ:ℂ≃ₜℂ))^[p]) ''
      ((fun z:ℂ=>(1:ℂ)*z) ''littleFill R.L)=
      ((fun z:ℂ=>(1:ℂ)*z) ''littleFill R.L):=by
    have hF:(criticalIter d c∘(Homeomorph.refl ℂ:ℂ≃ₜℂ))=criticalIter d c:=by rfl
    have hA:(fun z:ℂ=>(1:ℂ)*z) ''littleFill R.L=littleFill R.L:=by simp
    rw[hF,hA]
    exact actual_return_image_little_fill hd R.L R.component R.connected R.bounded R.zero
  obtain ⟨T,hφ,hQ,hC⟩:=actual_near_class_cycle_from_correction_exact_witness hd hp D
    R'.component R'.bounded R'.full hK hConn hFull hNon one_ne_zero R.zero he he1
    (φ:=Homeomorph.refl ℂ) (q:=fun _=>0) (C:=∅)
    isCompact_empty (empty_subset _) (empty_subset _) rfl (by simp)
    contDiff_const (by intro z;simp[he]) (by simp) (by simp)
    (fun ω z hω hz=>actual_marked_little_fill_root_invariant hp R hω z hz) hIn hRet
  exact ⟨D,T,hφ,hQ,hC⟩

end GeneralMultibrot.ActualPrimitiveIdentityOriginalCycle
