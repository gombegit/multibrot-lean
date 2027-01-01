/- FIXED-high version of the true normalized rank comparison.
The fixed compact/support/reference data were chosen before the
comparison horizon. No high point is reselected for Q or rank count.
The patch fixes all actual marked cap paths, all actual
transformed original exterior arms, the original high base
point and the target-filled-set preimage. Consequently both
absolute high arms (with one shared integer per side) and all
relative raw rank caps transfer, while the genuine high
Böttcher normalization is installed. -/
module
public import GeneralMultibrot.ActualB13FixedRankPatchControl
public import GeneralMultibrot.ActualB13NormalizedComparisonQC
public import GeneralMultibrot.ActualB13ChooseOuterReferencePoint
public import GeneralMultibrot.ActualB13PairedExteriorConnector
public import GeneralMultibrot.ActualB13OriginalHighArmMotion
public import GeneralMultibrot.ActualB13PatchedHighArmCmp
public import GeneralMultibrot.ActualB13HighArmPath
public import GeneralMultibrot.ActualB13CapCommonDeck
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_fixed_normalized_exterior_rank_patch {d n M:ℕ}(hd:2≤d)(hn:0<n)
    {a b a₀ b₀:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (ha₀:a₀∈multibrotSet d)(hb₀:b₀∈multibrotSet d)
    {K K':Set ℂ}(hK:K⊆filledJuliaSet d a)(hK':K'⊆filledJuliaSet d b)
    (Ja Jb Q:ℂ≃ₜℂ)(hIa:Ja '' K=filledJuliaSet d a₀)(hIb:Jb '' K'=filledJuliaSet d b₀)
    {βa βb βQ:NoWanderingDomains.BeltramiCoeff}
    (hJa:NoWanderingDomains.IsQCAnalytic Ja βa)(hJb:NoWanderingDomains.IsQCAnalytic Jb βb)
    (hQqc:NoWanderingDomains.IsQCAnalytic Q βQ)
    {Ccap:ℝ}(hCcap:1≤Ccap)(D:FixedRankPatchControl hd a b a₀ b₀ Ja Jb Ccap)
    (hMa:∀k:ℕ,Ja (criticalOrbit d a (n*k))=criticalOrbit d a₀ k)
    (hMb:∀k:ℕ,Jb (criticalOrbit d b (n*k))=criticalOrbit d b₀ k)
    (hQ:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (n*k))=criticalOrbit d b (n*k))
    {R₀:ℝ}(hR₀:0<R₀)(hR₀1:R₀≤1)
    (hOuter:∀t≥R₀,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    {La Lb:ℂ→ℂ}(hLa:ContinuousOn La exteriorLogHalf)(hLb:ContinuousOn Lb exteriorLogHalf)
    (hEa:∀z∈exteriorLogHalf,exp (La z)=globalPhi d hd a₀ (Ja (globalChi d hd a (exp z))))
    (hEb:∀z∈exteriorLogHalf,exp (Lb z)=globalPhi d hd b₀ (Jb (globalChi d hd b (exp z))))
    (hPa:∀z∈exteriorLogHalf,0<(La z).re)(hPb:∀z∈exteriorLogHalf,0<(Lb z).re)
    {ι:Type*}[Finite ι](x y:ι→ℂ)(A Ba Bb:ι→ℝ)
    (hx:∀i,x i∈K)(hy:∀i,y i∈K')
    (hA:∀i,A i∈landingAngles d hd a (x i))(hA':∀i,A i∈landingAngles d hd b (y i))
    (hSafe:∀i,x i∉positivePostcritical d a)(hSafe':∀i,y i∉positivePostcritical d b)
    (hRays:∀i,∀t:ℝ,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (A i)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (A i)) t)
    (hBa:∀i,Ba i∈landingAngles d hd a₀ (Ja (x i)))
    (hBb:∀i,Bb i∈landingAngles d hd b₀ (Jb (y i)))
    (hLima:∀i,Tendsto (fun t:ℝ=>La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*Ba i:ℝ)*I)))
    (hLimb:∀i,Tendsto (fun t:ℝ=>Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*Bb i:ℝ)*I)))
    (ra rb Ca Cb:ι→ℝ)(hra:∀i,0<ra i)(hrb:∀i,0<rb i)(hCa:∀i,0≤Ca i)(hCb:∀i,0≤Cb i)
    (haCone:∀i,∀t∈Ioo 0 (ra i),‖La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)-(2*Real.pi*Ba i:ℝ)*I‖≤
      Ca i*(La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)).re)
    (hbCone:∀i,∀t∈Ioo 0 (rb i),‖Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)-(2*Real.pi*Bb i:ℝ)*I‖≤
      Cb i*(Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)).re)
    (hCaps:∀i j,Lnd (finitePostcritical d b₀ M)ᶜ
      ((Jb∘Q∘Ja.symm)∘directPhysicalRankCap hd a₀ (Ja (x i)) (Ja (x j)) (Ba i) (Ba j) 1)
      (directPhysicalRankCap hd b₀ (Jb (y i)) (Jb (y j)) (Bb i) (Bb j) 1)):
    ∃F:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F β ∧
      EqOn F (Jb∘Q∘Ja.symm) (Ja '' physicalGreenCap d a D.W) ∧
      (∀k∈Icc (1:ℕ) M,F (criticalOrbit d a₀ k)=criticalOrbit d b₀ k) ∧
      (∀t≥D.δ,∀θ:ℝ,F (directPhysicalStrip hd a₀ (t,θ))=directPhysicalStrip hd b₀ (t,θ)) ∧
        ∃ka kb:ℤ,
          (∀i,Lnd (finitePostcritical d b₀ M)ᶜ
            (F∘highPhysicalArm hd a₀ (Ja (x i)) D.δ 0 (Ba i+ka))
            (highPhysicalArm hd b₀ (Jb (y i)) D.δ 0 (Bb i+kb))) ∧
          ∀i j,∀s s':ℝ,0<s→0<s'→Lnd (finitePostcritical d b₀ M)ᶜ
            (F∘directPhysicalRankCap hd a₀ (Ja (x i)) (Ja (x j)) (Ba i+ka) (Ba j+ka) s)
            (directPhysicalRankCap hd b₀ (Jb (y i)) (Jb (y j)) (Bb i+kb) (Bb j+kb) s'):=by
  classical
  let G:=Ja.symm.trans (Q.trans Jb)
  obtain ⟨βG,hG⟩:=actual_normalized_comparison_QC Ja Jb Q hJa hJb hQqc
  have hG':NoWanderingDomains.IsQCAnalytic G βG:=hG
  have hSa(i:ι):Ja (x i)∉positivePostcritical d a₀:=(actual_model_return_marks_avoid hn Ja hMa).1 _ (hSafe i)
  have hSb(i:ι):Jb (y i)∉positivePostcritical d b₀:=(actual_model_return_marks_avoid hn Jb hMb).1 _ (hSafe' i)
  let CaCtrl:=Ja '' physicalGreenCap d a D.W
  let CbCtrl:=Jb '' physicalGreenCap d b D.W
  have hOuter1:∀t≥(1:ℝ),∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ):=
    fun t ht θ=>hOuter t (hR₀1.trans ht) θ
  have hImage:G '' CaCtrl=CbCtrl:=
    (actual_fixed_hybrid_compact_image_pair hd ha hb Ja Jb D.hW).2.2 Q hOuter1
  obtain ⟨F,β,hF,hFix,hHi⟩:=D.patch G βG hG' hImage.le
  have hCa1:Ja '' physicalGreenCap d a 1⊆CaCtrl:=by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz.trans D.hW,rfl⟩
  have hFillA:filledJuliaSet d a₀⊆Ja '' physicalGreenCap d a 1:=by
    rw[←hIa]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,by change greenPotential d a z≤1;rw[greenPotential_zero_of_mem_filled hd (hK hz)];norm_num,rfl⟩
  have hFillB:filledJuliaSet d b₀⊆Jb '' physicalGreenCap d b 1:=by
    rw[←hIb]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,by change greenPotential d b z≤1;rw[greenPotential_zero_of_mem_filled hd (hK' hz)];norm_num,rfl⟩
  have hSmall:G '' (Ja '' physicalGreenCap d a 1)=Jb '' physicalGreenCap d b 1:=
    (actual_fixed_hybrid_compact_image_pair hd ha hb Ja Jb le_rfl).2.2 Q hOuter1
  have hPre:G ⁻¹' filledJuliaSet d b₀⊆Ja '' physicalGreenCap d a 1:=by
    intro z hz
    have h:G z∈G '' (Ja '' physicalGreenCap d a 1):=hSmall.symm ▸ hFillB hz
    obtain ⟨w,hw,he⟩:=h
    exact G.injective he ▸ hw
  let H:=D.δ
  let H₀:=D.H₀
  let p:=Ja (directPhysicalStrip hd a (H₀,0))
  let P:=fun i:ι=>Ja∘highPhysicalArm hd a (x i) H₀ 0 (A i)
  let C:=fun i j:ι=>directPhysicalRankCap hd a₀ (Ja (x i)) (Ja (x j)) (Ba i) (Ba j) 1
  have hP(i:ι):P i '' I₁⊆CaCtrl:=by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,actual_high_arm_in_fixed_green_cap hd ha (hK (hx i)) D.hH₀ D.hH₀W ht,rfl⟩
  have hp:p∈CaCtrl:=by
    refine ⟨directPhysicalStrip hd a (H₀,0),?_,rfl⟩
    change greenPotential d a (directPhysicalStrip hd a (H₀,0))≤D.W
    rw[directPhysicalStrip_green hd ha D.hH₀]
    exact D.hH₀W
  have hX(i:ι):Ja (x i)∈filledJuliaSet d a₀:=hIa ▸ mem_image_of_mem Ja (hx i)
  have hCapBound(i j:ι):C i j '' I₁⊆CaCtrl:=by
    rintro _ ⟨t,ht,rfl⟩
    exact D.lowA (actual_rank_cap_in_fixed_green_cap hd ha₀ (hX i) (hX j) one_pos hCcap ht)
  have hMk:∀k∈Icc (1:ℕ) M,F (criticalOrbit d a₀ k)=criticalOrbit d b₀ k:=by
    intro k hk
    have hZ:criticalOrbit d a₀ k∈filledJuliaSet d a₀:=
      actual_positive_postcritical_in_filled hd ha₀ (finitePostcritical_subset_positive d a₀ M ⟨k,hk,rfl⟩)
    rw[hFix (hCa1 (hFillA hZ))]
    change Jb (Q (Ja.symm (criticalOrbit d a₀ k)))=criticalOrbit d b₀ k
    rw[←hMa k,Ja.symm_apply_apply,hQ k hk,hMb k]
  have hMap:=actual_direct_finite_postcritical_complement_transport F hMk
  have hEnd:F p=Jb (directPhysicalStrip hd b (H₀,0)):=by
    rw[hFix hp]
    change Jb (Q (Ja.symm (Ja (directPhysicalStrip hd a (H₀,0)))))=_
    rw[Ja.symm_apply_apply,hOuter H₀ (hR₀1.trans D.hH₀1) 0]
  obtain ⟨Γ,hΓ,hΓ'⟩:=actual_paired_outside_connector F G
    (fun z hz=>hFix (hCa1 (hPre hz))) (hFillA.trans D.hBall) (hPre.trans D.hBall)
    D.modelRef D.origRef
  have hΓb:FullPath (filledJuliaSet d b₀)ᶜ (directPhysicalStrip hd b₀ (H,0))
      (Jb (directPhysicalStrip hd b (H₀,0))) (F∘Γ):=by
    rw[←hHi H le_rfl 0,←hEnd];exact hΓ'
  have hEqP:∀i,EqOn (F∘Ja∘highPhysicalArm hd a (x i) H₀ 0 (A i))
      (Jb∘highPhysicalArm hd b (y i) H₀ 0 (A i)) I₁:=by
    intro i t ht
    change F (P i t)=Jb (highPhysicalArm hd b (y i) H₀ 0 (A i) t)
    have hZ:P i t∈CaCtrl:=hP i ⟨t,ht,rfl⟩
    rw[hFix hZ]
    change Jb (Q (Ja.symm (Ja (highPhysicalArm hd a (x i) H₀ 0 (A i) t))))=_
    rw[Ja.symm_apply_apply]
    exact congrArg Jb (actual_original_high_arm_motion hd Q (A₀ := 0) hR₀
      (hR₀1.trans D.hH₀1) (hA i) (hA' i) (hRays i) hOuter ht)
  obtain ⟨ka,kb,hArms⟩:=actual_patched_high_arm_comparison hd ha hb ha₀ hb₀ hK hK' Ja Jb F hIa hIb hMap
    hLa hLb hEa hEb hPa hPb x y A Ba Bb hBa hBb hLima hLimb ra rb Ca Cb hra hrb hCa hCb haCone hbCone
    D.hH₀ D.hδ hΓ hΓb (fun _ _=>rfl) hEqP
  refine ⟨F,β,hF,hFix,hMk,hHi,ka,kb,hArms,?_⟩
  intro i j s s' hs hs'
  have hC:Lnd (finitePostcritical d b₀ M)ᶜ (F∘C i j)
      (directPhysicalRankCap hd b₀ (Jb (y i)) (Jb (y j)) (Bb i) (Bb j) 1):=
    (hCaps i j).congr (fun t ht=>by
      change G (C i j t)=F (C i j t)
      exact (hFix (hCapBound i j ⟨t,ht,rfl⟩)).symm)
      (fun _ _=>rfl)
  have hD:=actual_normalized_paired_cap_heights hd ha₀ hb₀ hs hs' (hBa i) (hBa j) (hBb i) (hBb j)
    (hSa i) (hSa j) (hSb i) (hSb j) F F.continuous hMap hC
  rw[actual_direct_cap_common_deck hd a₀ (Ja (x i)) (Ja (x j)) (Ba i) (Ba j) s ka,
    actual_direct_cap_common_deck hd b₀ (Jb (y i)) (Jb (y j)) (Bb i) (Bb j) s' kb]
  exact hD

end GeneralMultibrot.ActualNormalizedFilledEnd
