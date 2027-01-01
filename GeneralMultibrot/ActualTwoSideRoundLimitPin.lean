/- The child-side normalized access maps have the same actual
physical iterate projection. Their two genuine basepoint limits
therefore pin the exact same local inverse, with no arbitrary
additional round-by-round lift assumption. -/
module
public import GeneralMultibrot.ActualTwoSideRoundsStep
public import GeneralMultibrot.ActualMotionAnalyticLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_two_side_round_pin_from_limits {h k:ℝ}
    {A A' B B' Φ G G' R R₀ R₁ F:ℂ→ℂ}
    (hAm:MapsTo A (S h) (ball 0 1))(hBm:MapsTo B (S h) (ball 0 1))
    (hΦm:MapsTo Φ (S h) (S k))
    (hG'd:DifferentiableOn ℂ G' (ball 0 1))(hG'm:MapsTo G' (ball 0 1) (ball 0 1))(hG'0:G' 0=0)
    (hFd:Differentiable ℂ F)
    (hR₀:DifferentiableOn ℂ R₀ (ball 0 1))(hR₁:DifferentiableOn ℂ R₁ (ball 0 1))
    (hR₁reg:deriv R₁ 0≠0)
    (hParent:∀u∈ball (0:ℂ) 1,F (R (G u))=R u)
    (hCross:∀u∈ball (0:ℂ) 1,F (R₀ (G' u))=R₁ u)
    (hRel:∀z∈S h,R (A z)=R₁ (B z))
    (hRel':∀z∈S k,R (A' z)=R₀ (B' z))
    (hEqA:∀z∈S h,A' (Φ z)=G (A z))
    {ι:Type*}{l:Filter ι}[l.NeBot]{γ:ι→ℂ}
    (hγ:∀ᶠ t in l,γ t∈S h)
    (hB0:Tendsto (B∘γ) l (𝓝 0))(hB'0:Tendsto (fun t=> B' (Φ (γ t))) l (𝓝 0)):
    (∀ᶠ t in l,B' (Φ (γ t))=G' (B (γ t)))∧
    ∃w∈S h,B' (Φ w)=G' (B w):=by
  let P:=F∘R₀
  have hPd:DifferentiableOn ℂ P (ball 0 1):=hFd.differentiableOn.comp hR₀ (mapsTo_univ _ _)
  have h0:(0:ℂ)∈ball 0 1:=by simp
  have hReg:deriv P 0≠0:=by
    have H:=((hPd.differentiableAt (isOpen_ball.mem_nhds (hG'm h0))).hasDerivAt.comp 0
      ((hG'd.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt)).deriv
    have he:(P∘G')=ᶠ[𝓝 (0:ℂ)]R₁:=Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hCross
    rw[he.deriv_eq,hG'0] at H
    intro h;rw[h,zero_mul] at H;exact hR₁reg H
  obtain ⟨r,hr,_,hInj⟩:=ActualMotionBersDifferential.inj_near isOpen_ball hPd h0 hReg
  have hG0:Tendsto (fun t=>G' (B (γ t))) l (𝓝 0):=by
    have H:=((hG'd.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt.tendsto.comp hB0)
    rwa[hG'0] at H
  have hPhys:∀z∈S h,P (B' (Φ z))=P (G' (B z)):=by
    intro z hz
    change F (R₀ (B' (Φ z)))=F (R₀ (G' (B z)))
    rw[←hRel' _ (hΦm hz),hEqA _ hz,hParent _ (hAm hz),hRel _ hz,hCross _ (hBm hz)]
  have H:∀ᶠ t in l,B' (Φ (γ t))=G' (B (γ t)):=by
    filter_upwards[hγ,hB'0.eventually (ball_mem_nhds _ hr),hG0.eventually (ball_mem_nhds _ hr)] with t ht hBt hGt
    exact hInj hBt hGt (hPhys _ ht)
  obtain ⟨t,ht,hEq⟩:=(hγ.and H).exists
  exact ⟨H,γ t,ht,hEq⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
