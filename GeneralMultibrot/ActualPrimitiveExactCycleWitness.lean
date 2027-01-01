/- Reconstructed actual cycle from a genuine compactly supported root
equivariant small correction, its exact return equation on the
virtual compact core and the actual original admissible source.
The analytic existence of this correction is a separate obligation. -/
module
public import GeneralMultibrot.ActualPrimitiveNearClassActualCycle
public import GeneralMultibrot.ActualPrimitivePseudoDerivative
public import GeneralMultibrot.ActualPrimitiveAdmissiblePowerFiber
public import GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle GeneralMultibrot.ActualPrimitivePseudoDerivative
open GeneralMultibrot.ActualPrimitiveAdmissiblePowerFiber
open GeneralMultibrot.ActualPrimitiveCompactPhaseFullness GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualPrimitiveExactCycleWitness
set_option maxHeartbeats 4500000

/-- No connectedness of the original parameter orbit is required. The
virtual core's genuine exact return, compact support and global root
equivariance suffice to construct its full physical phase cycle. -/
theorem actual_near_class_cycle_from_correction_exact_witness {d p:ℕ}(hd:2≤d)(hp:0<p){c Z:ℂ}
    (D:AdmissibleSource d p c)(hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    (hVb:IsBounded D.V)(hVf:IsPreconnected D.Vᶜ)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)(hFull:IsPreconnected Kᶜ)(hNon:K.Nontrivial)
    (hZ:Z≠0)(h0:(0:ℂ)∈K){b e:ℝ}(he:0≤e)(he1:e<1)
    {φ:ℂ≃ₜℂ}{q:ℂ→ℂ}{C:Set ℂ}(hC:IsCompact C)(hCE:C⊆D.E)
    (hClose:C⊆(fun z:ℂ=>Z*z) ''thickening b K)
    (hφ0:φ 0=0)(hEq:∀z,φ z=z+q z)(hSmooth:ContDiff ℝ 1 q)
    (hSmall:∀z,‖fderiv ℝ q z‖≤e)(hOff:∀z∉C,φ z=z)
    (hEquiv:∀ω z:ℂ,ω^d=1→φ (ω*z)=ω*φ z)
    (hRot:∀ω z:ℂ,ω^d=1→z∈K→ω*z∈K)
    (hIn:(fun z:ℂ=>Z*z) ''K⊆D.E)
    (hReturn:((criticalIter d c∘φ)^[p]) ''((fun z:ℂ=>Z*z) ''K)=((fun z:ℂ=>Z*z) ''K)):
    ∃T:ActualCycle d p c D Z K b e,T.φ=φ∧T.Q=q∧T.C=C:=by
  let f:=criticalIter d c
  let F:=f∘φ
  let A:=(fun z:ℂ=>Z*z) ''K
  let W:=fun i:ℕ=>f^[i] ''D.E
  let P:=fun i:ℕ=>F^[i] ''A
  let H:=Homeomorph.mulLeft₀ Z hZ
  have hA:IsCompact A:=hK.image (continuous_const.mul continuous_id)
  have hAc:IsPreconnected A:=hConn.image _ (continuous_const.mul continuous_id).continuousOn
  have hAf:IsPreconnected Aᶜ:=by
    have heq:H ''Kᶜ=Aᶜ:=by change H ''Kᶜ=(H ''K)ᶜ;exact H.image_compl K
    rw[←heq];exact hFull.image _ H.continuous.continuousOn
  have hAn:A.Nontrivial:=by
    obtain ⟨x,hx,y,hy,hne⟩:=hNon
    exact ⟨Z*x,mem_image_of_mem _ hx,Z*y,mem_image_of_mem _ hy,
      fun he=>hne (mul_left_cancel₀ hZ he)⟩
  obtain ⟨hComp,hStep,hPeriod,hDis⟩:=actual_pseudo_phase_separated hp D hCE hOff hIn hA hAc hReturn
  have hPW (i:ℕ)(hi:0 < i)(hip:i ≤ p):P i⊆W i:=by
    rintro _ ⟨z,hz,rfl⟩
    rw[actual_pseudo_source_iterate D hCE hOff z (hIn hz) i hi hip]
    exact mem_image_of_mem _ (actual_compact_supported_homeo_maps hCE hOff (hIn hz))
  have hTailMap (i:ℕ)(hi:0 < i)(hip:i < p):f^[p-i] ''P i=A:=by
    have heq:∀y∈P i,f^[p-i] y=F^[p-i] y:=by
      rintro _ ⟨z,hz,rfl⟩
      change f^[p-i] (F^[i] z)=F^[p-i] (F^[i] z)
      have heq:F^[i] z=f^[i] (φ z):=
        actual_pseudo_source_iterate D hCE hOff z (hIn hz) i hi hip.le
      calc f^[p-i] (F^[i] z)=f^[p-i] (f^[i] (φ z)):=congrArg _ heq
        _=f^[p] (φ z):=by rw[←iterate_add_apply,Nat.sub_add_cancel hip.le]
        _=F^[p] z:=(actual_pseudo_source_iterate D hCE hOff z (hIn hz) p hp le_rfl).symm
        _=F^[p-i] (F^[i] z):=by rw[←iterate_add_apply,Nat.sub_add_cancel hip.le]
    calc _=F^[p-i] ''P i:=image_congr (fun y hy=>heq y hy)
         _=A:=by dsimp[P];rw[←image_comp,←iterate_add,Nat.sub_add_cancel hip.le,hReturn]
  have hWopen (i:ℕ):IsOpen (W i):=actual_polynomial_iterate_open hd c i _ D.openE
  have hTailInj (i:ℕ)(hi:0 < i)(hip:i < p):InjOn (f^[p-i]) (W i):=
    actual_admissible_tail_inj hd hp D hE hVb hVf hi hip.le
  have hNontr (i:ℕ)(hip:i < p):(P i).Nontrivial:=by
    by_cases hi:i=0
    · subst i;simpa[P] using hAn
    · have hSurj:=hTailMap i (by omega) hip
      obtain ⟨a,ha,b,hb,hne⟩:=hAn
      obtain ⟨x,hx,hex⟩:=hSurj.symm▸ha
      obtain ⟨y,hy,hey⟩:=hSurj.symm▸hb
      exact ⟨x,hx,y,hy,fun h=>hne (hex.symm.trans (h▸hey))⟩
  have hFullPhase (i:ℕ)(hip:i < p):IsPreconnected (P i)ᶜ:=by
    by_cases hi:i=0
    · subst i;simpa[P] using hAf
    have hi':0 < i := by omega
    let G:=f^[p-i]
    let R:=G⁻¹'A
    have hPsub:P i⊆R:=by
      intro z hz
      change f^[p-i] z∈A
      rw[←hTailMap i hi' hip]
      exact mem_image_of_mem _ hz
    have hPW':P i⊆W i:=hPW i hi' hip.le
    have hLocal:P i=W i∩R:=by
      refine subset_antisymm (subset_inter hPW' hPsub) ?_
      rintro z ⟨hz,hzR⟩
      change f^[p-i] z∈A at hzR
      rw[←hTailMap i hi' hip] at hzR
      obtain ⟨w,hw,heq⟩:=hzR
      have he:=hTailInj i hi' hip (hPW' hw) hz heq
      exact he▸hw
    obtain ⟨a,ha⟩:=(hNontr i hip).nonempty
    have hCompEq:connectedComponentIn R a=P i:=by
      refine subset_antisymm ?_ ((hComp i).2.subset_connectedComponentIn ha hPsub)
      have hc:IsPreconnected (connectedComponentIn R a):=isPreconnected_connectedComponentIn
      have hsub:connectedComponentIn R a⊆R:=connectedComponentIn_subset _ _
      have hCover:connectedComponentIn R a⊆W i∪(P i)ᶜ:=by
        intro z hz;by_cases hzP:z∈P i
        · exact Or.inl (hPW' hzP)
        · exact Or.inr hzP
      intro z hz
      by_contra hn
      obtain ⟨v,hv,hvv⟩:=hc (W i) (P i)ᶜ (hWopen i) (hComp i).1.isClosed.isOpen_compl hCover
        ⟨a,mem_connectedComponentIn (hPsub ha),hPW' ha⟩ ⟨z,hz,hn⟩
      exact hvv.2 (hLocal.symm▸⟨hvv.1,hsub hv⟩)
    rw[←hCompEq]
    exact actual_compact_preimage_component_full (show Continuous (f^[p-i]) from (show Continuous f from by unfold f criticalIter;fun_prop).iterate _)
      (actual_polynomial_iterate_open hd c _) hA hAf (hCompEq.symm▸(hComp i).1.isBounded)
  have hComplete:F⁻¹'(F ''A)=A:=by
    refine subset_antisymm ?_ (fun z hz=>mem_image_of_mem F hz)
    rintro z ⟨w,hw,heq⟩
    have hfEq:f (φ z)=f (φ w):=heq.symm
    by_cases hw0:φ w=0
    · have he0:φ z=0:=by
        change (φ z)^d+c=(φ w)^d+c at hfEq
        rw[hw0,zero_pow (by omega:d≠0),zero_add] at hfEq
        have hP:(φ z)^d=0:=by linear_combination hfEq
        by_contra hne;exact pow_ne_zero _ hne hP
      exact (φ.injective (he0.trans hw0.symm)).symm▸hw
    · obtain ⟨ζ,⟨hζ,heζ⟩,_⟩:=(criticalIter_eq_iff_rotation (d:=d) (c:=c) hw0).1 hfEq
      have hφE:φ z=φ (ζ*w):=by rw[hEquiv ζ w hζ];exact heζ
      rw[φ.injective hφE]
      obtain ⟨v,hv,rfl⟩:=hw
      exact ⟨ζ*v,hRot ζ v hζ hv,by ring⟩
  exact ⟨⟨φ,q,C,hC,hCE,hClose,hφ0,hEq,hSmooth,hSmall,hOff,hEquiv,
    fun i=>(hComp i).1,fun i=>(hComp i).2,hFullPhase,hNontr,hDis,hReturn,hComplete,
    fun z L n hn=>actual_pseudo_distortion_up_to hp D hC.isClosed hCE hSmooth hEq hOff he he1 hSmall z L n hn⟩,rfl,rfl,rfl⟩

end GeneralMultibrot.ActualPrimitiveExactCycleWitness
