/- Based inverse lifts of the same genuine physical return have
literal equality on the disk. In particular factoring a full
return at an intermediate actual phase does not change its sheet,
even if that sheet is an interior degree-d angular channel. -/
module
public import GeneralMultibrot.ActualCrossAccessLiftIdentity
public import GeneralMultibrot.ActualPhysicalInverseIterates
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_based_inverse_unique {F R₀ R₁ I J:ℂ→ℂ}
    (hF:Differentiable ℂ F)
    (hR₀:DifferentiableOn ℂ R₀ (ball 0 1))
    (hR₁:DifferentiableOn ℂ R₁ (ball 0 1))
    (hReg:∀z∈ball (0:ℂ) 1,deriv R₁ z≠0)
    (hId:DifferentiableOn ℂ I (ball 0 1))(hIm:MapsTo I (ball 0 1) (ball 0 1))(hI0:I 0=0)
    (hJd:DifferentiableOn ℂ J (ball 0 1))(hJm:MapsTo J (ball 0 1) (ball 0 1))(hJ0:J 0=0)
    (hI:∀z∈ball (0:ℂ) 1,F (R₀ (I z))=R₁ z)
    (hJ:∀z∈ball (0:ℂ) 1,F (R₀ (J z))=R₁ z):
    EqOn I J (ball (0:ℂ) 1):=by
  let Q:=F∘R₀
  have hQ:DifferentiableOn ℂ Q (ball 0 1):=hF.differentiableOn.comp hR₀ (mapsTo_univ _ _)
  have hQreg:∀z∈ball (0:ℂ) 1,deriv Q (I z)≠0:=by
    intro z hz
    have H:=((hQ.differentiableAt (isOpen_ball.mem_nhds (hIm hz))).hasDerivAt.comp z
      ((hId.differentiableAt (isOpen_ball.mem_nhds hz))).hasDerivAt).deriv
    have hEq:(Q∘I)=ᶠ[𝓝 z]R₁:=Filter.mem_of_superset (isOpen_ball.mem_nhds hz) hI
    rw[hEq.deriv_eq] at H
    intro h0
    rw[h0,zero_mul] at H
    exact hReg z hz H
  have hPin:I 0=J 0:=hI0.trans hJ0.symm
  exact local_lift_eq (convex_ball (0:ℂ) 1).isPreconnected hId.continuousOn hJd.continuousOn
    (q:=Q)
    (fun z hz=>by
      have hu:=hIm hz
      have hStrict:HasStrictDerivAt Q (deriv Q (I z)) (I z):=
        (hQ.analyticAt (isOpen_ball.mem_nhds hu)).hasStrictDerivAt
      have hInv:=hStrict.hasStrictFDerivAt_equiv (hQreg z hz)
      exact ⟨_,(hInv.toOpenPartialHomeomorph Q).open_source,hInv.mem_toOpenPartialHomeomorph_source,
        (hInv.toOpenPartialHomeomorph Q).injOn⟩)
    (fun z hz=>by change F (R₀ (I z))=F (R₀ (J z));rw[hI _ hz,hJ _ hz])
    (by simp: (0:ℂ)∈ball (0:ℂ) 1) hPin

theorem actual_based_inverse_factor {f R₀ Rmid R₁ I J K:ℂ→ℂ}{a b:ℕ}
    (hf:Differentiable ℂ f)(hR₀:DifferentiableOn ℂ R₀ (ball 0 1))
    (hR₁:DifferentiableOn ℂ R₁ (ball 0 1))(hReg:∀z∈ball (0:ℂ) 1,deriv R₁ z≠0)
    (hId:DifferentiableOn ℂ I (ball 0 1))(hIm:MapsTo I (ball 0 1) (ball 0 1))(hI0:I 0=0)
    (hJd:DifferentiableOn ℂ J (ball 0 1))(hJm:MapsTo J (ball 0 1) (ball 0 1))(hJ0:J 0=0)
    (hKd:DifferentiableOn ℂ K (ball 0 1))(hKm:MapsTo K (ball 0 1) (ball 0 1))(hK0:K 0=0)
    (hI:∀z∈ball (0:ℂ) 1,(Nat.iterate f (a+b)) (R₀ (I z))=R₁ z)
    (hJ:∀z∈ball (0:ℂ) 1,(Nat.iterate f b) (Rmid (J z))=R₁ z)
    (hK:∀z∈ball (0:ℂ) 1,(Nat.iterate f a) (R₀ (K z))=Rmid z):
    EqOn I (K∘J) (ball (0:ℂ) 1):=by
  apply actual_based_inverse_unique (hf.iterate (a+b)) hR₀ hR₁ hReg hId hIm hI0 (hKd.comp hJd hJm) (hKm.comp hJm)
    (by change K (J 0)=0;rw[hJ0,hK0]) hI
  intro z hz
  change (Nat.iterate f (a+b)) (R₀ (K (J z)))=R₁ z
  rw[Nat.add_comm a b,iterate_add_apply,hK _ (hJm hz),hJ _ hz]

end GeneralMultibrot.ActualNormalizedFilledEnd
