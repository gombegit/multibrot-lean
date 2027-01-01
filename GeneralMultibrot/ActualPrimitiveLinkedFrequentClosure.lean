/- Limit linked-class persistence on a fixed normalized target.
Requires admissibility only at the limit and marked path frequency
near it, not a continuous family of critical inverse source disks.
General-degree version of the local chart closure argument. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedTargetClosure
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
open GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
open GeneralMultibrot.ActualPrimitiveLinkedAdmissibleContinuation
open GeneralMultibrot.ActualPrimitiveLinkedTargetClosure
namespace GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
set_option autoImplicit false
set_option maxHeartbeats 4500000

def target (A:ℂ→ℂ)(Q:Set ℂ)(x:ℂ):Set ℂ:={z|A x*z∈Q}

def scaleChart {A:ℂ→ℂ}{Q:Set ℂ}{x:ℂ}
    (hA:A x≠0)(J:ℂ≃ₜ↥Q):ℂ≃ₜ↥(target A Q x):=
  J.trans ({
    toFun := fun z=>⟨(A x)⁻¹*z.val,by
      change A x*((A x)⁻¹*z.val)∈Q
      rw[←mul_assoc,mul_inv_cancel₀ hA,one_mul]
      exact z.property⟩
    invFun := fun z=>⟨A x*z.val,z.property⟩
    left_inv := by
      intro z
      apply Subtype.ext
      change A x*((A x)⁻¹*z.val)=z.val
      rw[←mul_assoc,mul_inv_cancel₀ hA,one_mul]
    right_inv := by
      intro z
      apply Subtype.ext
      change (A x)⁻¹*(A x*z.val)=z.val
      rw[←mul_assoc,inv_mul_cancel₀ hA,one_mul]
    continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
    continuous_invFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
  } : ↥Q ≃ₜ ↥(target A Q x))

/-- Fixed normalized target Q: one chooses a path at the LIMIT,
locally moves its endpoint, and compares it with an actually linked
path at one nearby sample. No chart hypothesis on all intervening
parameters or assumption of MLC. -/
theorem actual_scaled_target_link_of_frequently {d p:ℕ}{a c:ℂ}
    (A:ℂ→ℂ)(hA:Continuous A)(hAc:A c≠0)
    (Q:Set ℂ)(hQ:IsOpen Q)(J:ℂ≃ₜ↥Q)
    (hCfg:Config d p c)(h0:(0:ℂ)∈target A Q c)
    (hEnd:criticalOrbit d c p∈target A Q c)
    (hAvoid:∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉target A Q c)
    (hFr:∃ᶠ x in 𝓝 c,Linked d p x (target A Q x) a∧
      ∀i:Fin p,0 < i.val → criticalOrbit d x i.val∉target A Q x):
    Linked d p c (target A Q c) a:=by
  let E:=scaleChart hAc J
  have hPc:IsPathConnected (target A Q c):=by
    have hEq:range (fun z:ℂ=>(E z:ℂ))=target A Q c:=by
      ext z
      constructor
      · rintro ⟨w,rfl⟩
        exact (E w).property
      · intro hz
        exact ⟨E.symm ⟨z,hz⟩,congrArg Subtype.val (E.apply_symm_apply ⟨z,hz⟩)⟩
    rw[←hEq]
    exact isPathConnected_range (continuous_subtypeVal.comp E.continuous)
  obtain ⟨δ,hδ⟩:=hPc.joinedIn 0 h0 (criticalOrbit d c p) hEnd
  let γ:C(unitInterval,ℂ):=⟨δ,δ.continuous⟩
  have hγQ:range γ⊆target A Q c:=by
    rintro _ ⟨u,rfl⟩
    exact hδ u
  have hγ:(c,γ)∈MarkedPaths d p:=by
    refine ⟨hCfg,δ.source,δ.target,?_⟩
    intro u i hi he
    exact hAvoid i hi (he ▸ hγQ (mem_range_self u))
  obtain ⟨r,hr,hMark⟩:=moved_marked_near hγ
  let O:Set (ℂ×unitInterval):={q|A q.1*moved d p c γ q∈Q}
  have hOo:IsOpen O:=hQ.preimage ((hA.comp continuous_fst).mul (moved d p c γ).continuous)
  have hSub:({c}:Set ℂ)×ˢ(univ:Set unitInterval)⊆O:=by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    have h:x=c:=mem_singleton_iff.1 hx
    subst x
    change A c*moved d p c γ (c,u)∈Q
    have hh:=hγQ (mem_range_self u)
    simpa[moved,target] using hh
  obtain ⟨V,W,hVo,hWo,hcV,hW,hVW⟩:=generalized_tube_lemma
    (isCompact_singleton (x:=c)) (isCompact_univ (X:=unitInterval)) hOo hSub
  have hEv:∀ᶠ x in 𝓝 c,x∈V∧x∈ball c r∧ A x≠0:=
    by
      filter_upwards [hVo.mem_nhds (hcV (mem_singleton c)), ball_mem_nhds c hr,
        hA.continuousAt.eventually_ne hAc] with x hxV hxB hxA
      exact ⟨hxV, hxB, hxA⟩
  obtain ⟨x,⟨hLinked,hxAvoid⟩,hxV,hxBall,hAx⟩:=(hFr.and_eventually hEv).exists
  obtain ⟨η,hηQ,hη⟩:=hLinked
  let γx:C(unitInterval,ℂ):=(moved d p c γ).curry x
  have hγxQ:range γx⊆target A Q x:=by
    rintro _ ⟨u,rfl⟩
    exact hVW (show (x,u) ∈ V ×ˢ W from ⟨hxV,hW (mem_univ u)⟩)
  have hγx:(x,γx)∈MarkedPaths d p:=hMark x hxBall
  have hComp:=actual_disk_paths_joined (scaleChart hAx J) hxAvoid hη.target_mem hγx hηQ hγxQ
  have hMove:=moved_joined_on_ball hr hMark hxBall
  exact ⟨γ,hγQ,hη.trans (hComp.trans hMove.symm)⟩

/-- Exact correction connector needs actual admissibility ONLY at
the weak chart closure sample c. The nearby points must carry the
same center's marked path class and avoid actual intermediate marks
in the scaled target, as required by the quadratic OO definition. -/
theorem actual_scaled_target_frequent_corrected_all_neighborhood_link
    {d p:ℕ}(hd:2≤d)(hp:0<p){a c:ℂ}
    (A:ℂ→ℂ)(hA:Continuous A)(hAc:A c≠0)
    (Q:Set ℂ)(hQ:IsOpen Q)(J:ℂ≃ₜ↥Q)
    (D:AdmissibleSource d p c)(hV:D.V=target A Q c)
    (hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    (hVb:IsBounded D.V)(hVf:IsPreconnected D.Vᶜ)
    (hEnd:criticalOrbit d c p∈D.E)
    (hFr:∃ᶠ x in 𝓝 c,Linked d p x (target A Q x) a∧
      ∀i:Fin p,0 < i.val → criticalOrbit d x i.val∉target A Q x)
    {Z:ℂ}{K:Set ℂ}{b e:ℝ}
    (C:ActualCycle d p c D Z K b e)(h0:0∈K)
    (hAE:(fun z:ℂ=>Z*z) ''K⊆D.E):
    ∀V:Set ℂ,IsOpen V→(fun z:ℂ=>Z*z) ''K⊆V→Linked d p c V a:=by
  have hCfg:=actual_admissible_config_of_end D hEnd
  have hLinkV:Linked d p c D.V a:=by
    rw[hV]
    exact actual_scaled_target_link_of_frequently A hA hAc Q hQ J hCfg
      (hV ▸ D.inner D.zero) (hV ▸ D.inner hEnd)
      (hV ▸ actual_admissible_target_avoids_marks D) hFr
  have hChart:ℂ≃ₜ↥D.V:=hV.symm ▸ scaleChart hAc J
  have hLinkE:=actual_admissible_target_link_to_source hd D hE hVb hVf hChart hEnd hLinkV
  exact actual_virtual_cycle_linked_every_neighborhood hd hp D hE hVb hVf C h0 hAE hLinkE

end GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
