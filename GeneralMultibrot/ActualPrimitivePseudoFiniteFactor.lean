/- Actual finite corrected unicritical iterate has a genuine entire
holomorphic factor behind a uniformly controlled principal MRMT map.
Reconstruction: compile required. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFiniteUniformization
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoLocalQCGerm
open GeneralMultibrot.ActualPrimitivePseudoFiniteUniformization
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering
open NoWanderingDomains
namespace GeneralMultibrot.ActualPrimitivePseudoFiniteFactor
set_option maxHeartbeats 3000000

/-- Literal finite one-step fibres, including the critical value,
survive precomposition with the actual corrected homeomorphism. -/
theorem actual_pseudo_finite_fiber {d:ℕ}(hd:0<d)(c:ℂ)(φ:ℂ≃ₜℂ)(n:ℕ)(y:ℂ):
    {z:ℂ|(criticalIter d c∘φ)^[n] z=y}.Finite:=by
  let F:=criticalIter d c∘φ
  have hStep(w:ℂ):{z:ℂ|F z=w}.Finite:=by
    have hP:{z:ℂ|criticalIter d c z=w}.Finite:=by
      have he:{z:ℂ|criticalIter d c z=w}={z:ℂ|z^d=w-c}:=by ext z;simp[criticalIter,eq_sub_iff_add_eq]
      rw[he]
      by_cases hw:w-c=0
      · rw[hw]
        apply (finite_singleton (0:ℂ)).subset
        intro z hz
        exact eq_zero_of_pow_eq_zero hz
      · exact powerFiber_finite d hd _ hw
    change (φ⁻¹'{z:ℂ|criticalIter d c z=w}).Finite
    exact hP.preimage φ.injective.injOn
  induction n generalizing y with
  |zero=>simpa[Set.setOf_eq_eq_singleton] using finite_singleton y
  |succ n ih=>
    have he:{z:ℂ|F^[n+1] z=y}=⋃w∈{w:ℂ|F^[n] w=y},{z:ℂ|F z=w}:=by
      ext z;constructor
      · intro hz
        exact mem_iUnion.2 ⟨F z,mem_iUnion.2 ⟨by simpa[iterate_succ_apply] using hz,rfl⟩⟩
      · intro hz
        obtain ⟨w,hw⟩:=mem_iUnion.1 hz
        obtain ⟨hwy,hzw⟩:=mem_iUnion.1 hw
        change F^[n+1] z=y
        rw[iterate_succ_apply,show F z=w from hzw]
        exact hwy
    rw[he]
    exact (ih y).biUnion (fun w _=>hStep w)

theorem actual_pseudo_precritical_finite {d:ℕ}(hd:0<d)(c:ℂ)(φ:ℂ≃ₜℂ)(n:ℕ):
    {z:ℂ|∃i<n,(criticalIter d c∘φ)^[i] z=0}.Finite:=by
  have he:{z:ℂ|∃i<n,(criticalIter d c∘φ)^[i] z=0}=
      ⋃i:Fin n,{z:ℂ|(criticalIter d c∘φ)^[i.val] z=0}:=by
    ext z;constructor
    · rintro ⟨i,hi,he⟩;exact mem_iUnion.2 ⟨⟨i,hi⟩,he⟩
    · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact ⟨i.val,i.isLt,hi⟩
  rw[he]
  exact finite_iUnion (fun i=>actual_pseudo_finite_fiber hd c φ i.val 0)

/-- Corrected finite return uniformization with only the actual
number of correction-support visits in its distortion constant. -/
theorem actual_pseudo_finite_uniformization {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{β:BeltramiCoeff}(hφQC:IsQCAnalytic φ β)
    {q:ℂ→ℂ}{C:Set ℂ}(hC:IsCompact C)(hCE:C⊆D.E)
    (hφ0:φ 0=0)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)(hOff:∀z∉C,φ z=z)
    {e:ℝ}(he:0≤e)(he2:e<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤e)
    (L n:ℕ)(hn:n≤L*p):
    let F:=criticalIter d c∘φ
    ∃E:ℂ≃ₜℂ,∃b:BeltramiCoeff,IsQCAnalytic E b∧b.K≤((1+e)^2/(1-2*e))^L∧
      IsPrincipalSolution b E∧Differentiable ℂ ((F^[n])∘E.symm):=by
  classical
  let F:=criticalIter d c∘φ
  let κ:ℝ:=(1+e)^2/(1-2*e)
  have hk:1≤κ:=by dsimp[κ];rw[le_div_iff₀ (by linarith)];nlinarith
  have hφE:(φ:ℂ→ℂ)=id+q:=funext hφ
  have hφD:Differentiable ℝ φ:=by rw[hφE];exact differentiable_id.add (hq.differentiable (by norm_num))
  have hFD:Differentiable ℝ F:=(by unfold criticalIter;fun_prop:Differentiable ℂ (criticalIter d c)).restrictScalars ℝ |>.comp hφD
  have hqr:∀z,QR (κ^L) (fderiv ℝ (F^[n]) z):=fun z=>
    (actual_pseudo_qr_up_to hp D hC.isClosed hCE hq hφ hOff he he2 hSmall L n hn z).2
  let S:=⋃i:Fin n,(F^[i.val])⁻¹'C
  have hS:IsCompact S:=isCompact_iUnion fun i=>
    (actual_pseudo_iterate_proper (by omega:0<d) c φ i.val).isCompact_preimage hC
  have hφQ:∀w,QR κ (fderiv ℝ φ w):=by
    intro w;apply QR_near he2
    have hD:=((hasFDerivAt_id (𝕜:=ℝ) w).add ((hq.differentiable (by norm_num) w).hasFDerivAt)).fderiv
    rw[hφE,hD,add_sub_cancel_left];exact hSmall w
  have hφOff:∀w∉C,fderiv ℝ φ w=ContinuousLinearMap.id ℝ ℂ:=by
    intro w hw
    have heq:(φ:ℂ→ℂ)=ᶠ[𝓝 w]id:=Filter.eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hw) (fun z hz=>hOff z hz)
    rw[heq.fderiv_eq,fderiv_id]
  have hOffQR:∀z∉S,QR 1 (fderiv ℝ (F^[n]) z):=by
    intro z hz
    have hCount:((Finset.range n).filter (fun i=>F^[i] z∈C))=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro i hi
      obtain ⟨hiN,hiC⟩:=Finset.mem_filter.1 hi
      exact hz (mem_iUnion.2 ⟨⟨i,Finset.mem_range.1 hiN⟩,hiC⟩)
    have h:=actual_qr_visit_product (d:=d) (c:=c) (φ:=φ) (κ:=κ) hφD hφQ hφOff z n
    change QR (κ^((Finset.range n).filter (fun i=>F^[i] z∈C)).card) (fderiv ℝ (F^[n]) z) at h
    rwa[hCount,Finset.card_empty,pow_zero] at h
  let A:={z:ℂ|∃i<n,F^[i] z=0}
  have hA:A.Finite:=actual_pseudo_precritical_finite (by omega) c φ n
  have hLoc:∀z∉A,∃H:ℂ→ℂ,∃γ:BeltramiCoeff,IsQCAnalytic H γ∧H=ᶠ[𝓝 z](F^[n]):=by
    intro z hz
    exact actual_pseudo_finite_local_qc_germ hd hφQC hφ0 n (fun i hi he=>hz ⟨i,hi,he⟩)
  exact actual_finite_QR_uniformization (one_le_pow₀ hk) (hFD.iterate n) hqr hS hOffQR hA hLoc

end GeneralMultibrot.ActualPrimitivePseudoFiniteFactor
