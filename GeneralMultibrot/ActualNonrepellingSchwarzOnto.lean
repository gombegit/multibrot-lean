/- Degree-free Schwarz-on-to lemma for a genuine holomorphic
univalent return between nested physical pieces. -/
module
public import GeneralMultibrot.ActualFixedStarShrinks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualNonrepellingSchwarzOnto
set_option maxHeartbeats 1800000

theorem actual_schwarz_onto {U V:Set ℂ}{F:ℂ→ℂ}{b:ℂ}
    (hU:IsOpen U)(hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:Bornology.IsBounded V)
    (hF:Differentiable ℂ F)(hB:BijOn F U V)(hSub:U⊆V)(hb:b∈U)(hFix:F b=b)
    (hDer:‖deriv F b‖≤1):U=V:=by
  obtain ⟨D⟩:=actual_disk_coordinates hV hVs hVb (hSub hb)
  let G:=invFunOn F U
  have hInv:=hB.invOn_invFunOn
  have hGh:DifferentiableOn ℂ G V:=by
    have h: DifferentiableOn ℂ (invFunOn F U) (F '' U):=DifferentiableOn.invFunOn hF.differentiableOn hU hB.injOn
    rwa [hB.image_eq] at h
  have hGmap:MapsTo G V U:=(hB.symm hInv.symm).mapsTo
  have hGb:G b=b:=(congrArg G hFix.symm).trans (hInv.1 hb)
  have hGd:HasDerivAt G (deriv G b) b:=(hGh.differentiableAt (hV.mem_nhds (hSub hb))).hasDerivAt
  have hFd:HasDerivAt F (deriv F b) (G b):=by rw [hGb];exact (hF b).hasDerivAt
  have hD1:deriv F b*deriv G b=1:=(hFd.comp b hGd).unique ((hasDerivAt_id b).congr_of_eventuallyEq
    ((hV.eventually_mem (hSub hb)).mono fun w hw=>hInv.2 hw))
  have hNorm:‖deriv F b‖*‖deriv G b‖=1:=by rw [←norm_mul,hD1,norm_one]
  have hGD:1≤‖deriv G b‖:=by
    calc
      1=‖deriv F b‖*‖deriv G b‖:=hNorm.symm
      _≤1*‖deriv G b‖:=mul_le_mul_of_nonneg_right hDer (norm_nonneg _)
      _=_:=one_mul _
  let g:ℂ→ℂ:=D.ψ∘G∘D.φ
  have hGsub:MapsTo G V V:=hGmap.mono_right hSub
  have hg:DifferentiableOn ℂ g (ball 0 1):=D.ψd.comp (hGh.comp D.φd D.φb.mapsTo) (hGsub.comp D.φb.mapsTo)
  have hgMap:MapsTo g (ball 0 1) (ball 0 1):=D.ψb.mapsTo.comp (hGsub.comp D.φb.mapsTo)
  have hg0:g 0=0:=by dsimp [g];rw [D.φ0,hGb,D.ψ0]
  have hDφ:HasDerivAt D.φ (deriv D.φ 0) 0:=(D.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hDψ:HasDerivAt D.ψ (deriv D.ψ b) b:=(D.ψd.differentiableAt (hV.mem_nhds (hSub hb))).hasDerivAt
  have hD2:deriv D.ψ b*deriv D.φ 0=1:=by
    have hDψ':HasDerivAt D.ψ (deriv D.ψ b) (D.φ 0):=by rw [D.φ0];exact hDψ
    exact (hDψ'.comp 0 hDφ).unique ((hasDerivAt_id 0).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono fun w hw=>D.right w hw))
  have hDg:deriv g 0=deriv G b:=by
    have hGd':HasDerivAt G (deriv G b) (D.φ 0):=by rw [D.φ0];exact hGd
    have hDψ':HasDerivAt D.ψ (deriv D.ψ b) (G (D.φ 0)):=by rw [D.φ0,hGb];exact hDψ
    have hD:=hDψ'.comp 0 (hGd'.comp 0 hDφ)
    change deriv g 0=deriv G b
    rw [hD.deriv]
    calc
      _=(deriv D.ψ b*deriv D.φ 0)*deriv G b:=by ring
      _=deriv G b:=by rw [hD2,one_mul]
  have hMap:MapsTo g (ball 0 1) (closedBall (g 0) 1):=fun w hw=>by rw [hg0];exact ball_subset_closedBall (hgMap hw)
  have hNormg:‖deriv g 0‖=1:=le_antisymm (norm_deriv_le_one_of_mapsTo_ball hg hMap one_pos) (hDg.symm ▸ hGD)
  have hSlope:‖dslope g 0 0‖=1/1:=by rw [dslope_same,hNormg,div_one]
  have hAff:=affine_of_mapsTo_ball_of_norm_dslope_eq_div hg hMap (mem_ball_self one_pos) hSlope
  let ω:=dslope g 0 0
  have hω:‖ω‖=1:=by simpa only [ω,div_one] using hSlope
  have hωne:ω≠0:=norm_ne_zero_iff.1 (by rw [hω];norm_num)
  apply subset_antisymm hSub
  intro y hy
  let t:=ω⁻¹*D.ψ y
  have ht:t∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,norm_inv,hω,inv_one,one_mul]
    exact mem_ball_zero_iff.1 (D.ψb.mapsTo hy)
  have hgt:g t=D.ψ y:=by
    rw [hAff ht,hg0]
    simp only [sub_zero,zero_add,smul_eq_mul]
    change (ω⁻¹*D.ψ y)*ω=D.ψ y
    field_simp
  have hGu:G (D.φ t)∈U:=hGmap (D.φb.mapsTo ht)
  have hEy:G (D.φ t)=y:=D.ψb.injOn (hSub hGu) hy hgt
  exact hEy ▸ hGu

end GeneralMultibrot.ActualNonrepellingSchwarzOnto
