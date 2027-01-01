/- True marked based-disk scale is independent of the normalized
unit rotation of the universal covering disk. This transfers an
actual verified center Frame to arbitrary based disk choices. -/
module
public import GeneralMultibrot.UnboundedActualNormalizedCusp
public import GeneralMultibrot.UnboundedActualBufferedInverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualNormalizedCusp
namespace GeneralMultibrot.UnboundedBufferedScaleRotation
set_option maxHeartbeats 1200000

theorem actual_buffered_scale_rotation {d m:ℕ}{c:ℂ}{W:Set ℂ}{P Q:ℂ→ℂ}
    (hP:Univ Wᶜ P)(hQ:Univ Wᶜ Q)(h0:P 0=Q 0)
    {r ε:ℝ}(hr:r≤1){I:ℂ→ℂ}
    (hi:InjOn P (ball 0 r))
    (hI:DifferentiableOn ℂ I (ball 0 r))(hIm:MapsTo I (ball 0 r) (ball 0 1))
    (hI0:I 0=0)(hIe:∀u∈ball (0:ℂ) r,(criticalIter d c)^[m] (P (I u))=P u)
    (hNear:∀u∈ball (0:ℂ) r,‖I u-u‖≤ε):
    InjOn Q (ball 0 r)∧Q '' ball 0 r=P '' ball 0 r∧
    ∃ J:ℂ→ℂ,DifferentiableOn ℂ J (ball 0 r)∧MapsTo J (ball 0 r) (ball 0 1)∧J 0=0∧
      (∀u∈ball (0:ℂ) r,(criticalIter d c)^[m] (Q (J u))=Q u)∧
      ∀u∈ball (0:ℂ) r,‖J u-u‖≤ε:=by
  obtain ⟨η,hη,he⟩:=based_universal_covers_rotation hP hQ h0
  have hη0:η≠0:=norm_ne_zero_iff.1 (by rw [hη];norm_num)
  have hInv:‖η⁻¹‖=1:=by rw [norm_inv,hη,inv_one]
  have hMul (z:ℂ):‖η*z‖=‖z‖:=by rw [norm_mul,hη,one_mul]
  have hMul' (z:ℂ):‖η⁻¹*z‖=‖z‖:=by rw [norm_mul,hInv,one_mul]
  have hm:MapsTo (fun z:ℂ=>η*z) (ball 0 r) (ball 0 r):=fun z hz=>by exact mem_ball_zero_iff.2 ((hMul z).trans_lt (mem_ball_zero_iff.1 hz))
  have hn:MapsTo (fun z:ℂ=>η⁻¹*z) (ball 0 r) (ball 0 r):=fun z hz=>by exact mem_ball_zero_iff.2 ((hMul' z).trans_lt (mem_ball_zero_iff.1 hz))
  have hSub:ball (0:ℂ) r⊆ball 0 1:=ball_subset_ball hr
  have hJ (z:ℂ):η*(η⁻¹*z)=z:=by rw [←mul_assoc,mul_inv_cancel₀ hη0,one_mul]
  let J:ℂ→ℂ:=fun u=>η⁻¹*I (η*u)
  have hJm:MapsTo J (ball 0 r) (ball 0 1):=fun u hu=>by
    exact mem_ball_zero_iff.2 ((hMul' _).trans_lt (mem_ball_zero_iff.1 (hIm (hm hu))))
  refine ⟨?_,?_,J,?_,hJm,by simp[J,hI0],?_,?_⟩
  · intro x hx y hy hxy
    exact mul_left_cancel₀ hη0 (hi (hm hx) (hm hy)
      ((he x (hSub hx)).trans (hxy.trans (he y (hSub hy)).symm)))
  · apply subset_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨η*z,hm hz,he z (hSub hz)⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨η⁻¹*z,hn hz,?_⟩
      rw [←he _ (hSub (hn hz)),hJ]
  · exact (hI.comp (differentiableOn_id.const_mul η) hm).const_mul _
  · intro u hu
    rw [←he _ (hJm hu),show η*J u=I (η*u) from hJ _,hIe _ (hm hu),he _ (hSub hu)]
  · intro u hu
    have hrep:J u-u=η⁻¹*(I (η*u)-η*u):=by
      dsimp [J]
      rw [mul_sub,←mul_assoc,inv_mul_cancel₀ hη0,one_mul]
    rw [hrep,hMul']
    exact hNear _ (hm hu)

end GeneralMultibrot.UnboundedBufferedScaleRotation
