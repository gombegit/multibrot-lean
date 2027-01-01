/- Genuine comparison of different first-exit bands for nested
fixed-label projectors. Both use the same lower physical inverse
branch of the SAME input, and both interpolations are identity
at the d-power image of the common source annulus. The output
coordinates are allowed entirely different principal solutions.
The literal resulting Tan equality is not an assumed residual
identity. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSharedLowCapExteriorComparison
public import GeneralMultibrot.ActualPrimitiveSameLabelSequentialUniqueness
public import GeneralMultibrot.ActualPrimitiveMarkedGreenCutoffs
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveSameLabelSequentialUniqueness
open GeneralMultibrot.ActualPrimitiveTanGermIdentity
open GeneralMultibrot.ActualPrimitiveMarkedGreenCutoffs
open GeneralMultibrot.ActualPrimitiveSharedLowCapExteriorComparison
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveTwoBandNestedCompatibility
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem actual_two_band_nested_compatibility_seq
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {H₁ H₂ Ψ₁ Ψ₂ L₁ L₂:ℕ→ℂ≃ₜℂ}{β₁ β₂ βΨ₁ βΨ₂:ℕ→BeltramiCoeff}
    (hQ₁:∀j,IsQCAnalytic (H₁ j) (β₁ j))(hQ₂:∀j,IsQCAnalytic (H₂ j) (β₂ j))
    (hΨQ₁:∀j,IsQCAnalytic (Ψ₁ j) (βΨ₁ j))(hΨQ₂:∀j,IsQCAnalytic (Ψ₂ j) (βΨ₂ j))
    (hH₁0:∀j,H₁ j 0=0)(hH₂0:∀j,H₂ j 0=0)
    (hΨ₁0:∀j,Ψ₁ j 0=0)(hΨ₂0:∀j,Ψ₂ j 0=0)
    (hHy₁:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (H₁ j) z)
    (hHy₂:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (H₂ j) z)
    (hH₁J:∀z,Joint (fun j=>⇑(H₁ j)) H z)
    (hH₂J:∀z,Joint (fun j=>⇑(H₂ j)) H z)
    (hH₂I:∀z,Joint (fun j=>⇑(H₂ j).symm) H.symm z)
    (hΨ₁J:∀z,Joint (fun j=>⇑(Ψ₁ j)) H z)
    (hΨ₂I:∀z,Joint (fun j=>⇑(Ψ₂ j).symm) H.symm z)
    (hL₁:∀j z,L₁ j (H₁ j z)=Ψ₁ j z)
    (hL₂:∀j z,L₂ j (H₂ j z)=Ψ₂ j z)
    {W:Set ℂ}(hW:IsOpen W)(hConn:IsPreconnected W)(h0:(0:ℂ)∈W)
    {f g:ℕ→Tan d W}
    {U₁ U₂:ℕ→Set ℂ}(hU₁:∀j,IsOpen (U₁ j))(hU₂:∀j,IsOpen (U₂ j))
    (hfD:∀j,DifferentiableOn ℂ (fn (f j)) (U₁ j))
    (hgD:∀j,DifferentiableOn ℂ (fn (g j)) (U₂ j))
    (hConj₁:∀j z,H₁ j z∈U₁ j→fn (f j) (H₁ j z)=H₁ j (criticalIter d y z))
    (hConj₂:∀j z,H₂ j z∈U₂ j→fn (g j) (H₂ j z)=H₂ j (criticalIter d y z))
    {r a ell t u b S:ℝ}
    (hr:1<r)(hra:r<a)(haell:a<ell)(hellt:ell<t)(htu:t<u)(hub:u<b)(hbS:b<S)
    (hPow:t<ell^d)(huPow:u^d≤b)
    {e:ℝ}(huE:u<Real.exp e)
    (hCap₁:∀j z,Real.exp (greenPotential d y z)<Real.exp e→H₁ j z∈U₁ j)
    (hCap₂:∀j z,Real.exp (greenPotential d y z)<Real.exp e→H₂ j z∈U₂ j)
    {s:ℝ}(hs:Real.exp s<ell)
    (hLow:∀j z,greenPotential d y z≤s→Ψ₁ j z=Ψ₂ j z)
    (hHol₁:∀j,DifferentiableOn ℂ (L₁ j) (H₁ j '' {z|s<greenPotential d y z}))
    (hHol₂:∀j,DifferentiableOn ℂ (L₂ j) (H₂ j '' {z|s<greenPotential d y z}))
    (hShared:∀j z,ell<Real.exp (greenPotential d y z)→
      Real.exp (greenPotential d y z)<u→
      Ψ₁ j z=Ψ₂ j z ∧ Ψ₁ j (criticalIter d y z)=Ψ₂ j (criticalIter d y z)):
    ∀ᶠ j in atTop,f j=g j:=by
  let K:={z:ℂ|greenPotential d y z≤s}
  have hgreen:Continuous (greenPotential d y):=by
    have hp := (show Continuous (fun _ : ℂ => y) from continuous_const).prodMk (show Continuous (@id ℂ) from continuous_id)
    have hc := (continuous_greenPotential d hd).comp hp
    exact hc
  have hK:IsClosed K:=isClosed_le hgreen continuous_const
  let J:ℕ→ℂ≃ₜℂ:=fun j=>(L₁ j).trans (L₂ j).symm
  -- G is the exact comparison after source hybrid coordinate, not
  -- an independently normalized chart.
  let G':ℕ→ℂ≃ₜℂ:=fun j=>((Ψ₁ j).trans (Ψ₂ j).symm).trans (H₂ j)
  have hJH:∀j z,J j (H₁ j z)=G' j z:=by
    intro j z
    change (L₂ j).symm (L₁ j (H₁ j z))=H₂ j ((Ψ₂ j).symm (Ψ₁ j z))
    rw[hL₁]
    apply (L₂ j).injective
    rw[(L₂ j).apply_symm_apply,hL₂,(Ψ₂ j).apply_symm_apply]
  have hG0:∀j,G' j 0=0:=by
    intro j
    change H₂ j ((Ψ₂ j).symm (Ψ₁ j 0))=0
    have hi:(Ψ₂ j).symm 0=0:=by apply (Ψ₂ j).injective;rw[(Ψ₂ j).apply_symm_apply,hΨ₂0]
    rw[hΨ₁0 j,hi,hH₂0]
  have hGQ:∀j,∃γ:BeltramiCoeff,IsQCAnalytic (G' j) γ:=by
    intro j
    have hQ:=hΨQ₂ j
    have he:hQ.1.1.homeomorph (⇑(Ψ₂ j))=Ψ₂ j:=
      Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
    obtain ⟨δ,hδ⟩:=hQ.inverse_isQCAnalytic
    rw[he] at hδ
    obtain ⟨η,hη⟩:=qc_comp hδ (hΨQ₁ j)
    obtain ⟨δ',hcomp⟩:=qc_comp (hQ₂ j) hη
    exact ⟨δ',hcomp⟩
  choose γ hγ using hGQ
  have hGJ:∀z,Joint (fun j=>⇑(G' j)) H z:=by
    intro z
    have hp:= (hΨ₂I (H z)).at tendsto_fst (hΨ₁J z)
    rw[H.symm_apply_apply] at hp
    exact (hH₂J z).at tendsto_fst hp
  have hCmp(j:ℕ):DifferentiableOn ℂ (J j) (H₁ j '' Kᶜ) ∧
      MapsTo (J j) (H₁ j '' Kᶜ) (H₂ j '' Kᶜ) ∧
      (∀z∈K,J j (H₁ j z)=H₂ j z)∧
      ∀z,Ψ₁ j z=Ψ₂ j z→J j (H₁ j z)=H₂ j z:=by
    apply actual_shared_low_cap_exterior_comparison hK (hL₁ j) (hL₂ j) (hLow j)
    · rw [show Kᶜ={z|s<greenPotential d y z} by ext z;simp[K,not_le]];exact hHol₁ j
    · rw [show Kᶜ={z|s<greenPotential d y z} by ext z;simp[K,not_le]];exact hHol₂ j
  have hJ:∀j,DifferentiableOn ℂ (J j)
      (H₁ j '' {z:ℂ|z∉filledJuliaSet d y∧ell<‖globalPhi d hd y z‖}):=by
    intro j
    apply (hCmp j).1.mono
    rintro _ ⟨z,⟨hz,hzL⟩,rfl⟩
    refine mem_image_of_mem (H₁ j) ?_
    change ¬greenPotential d y z≤s
    have hDom:(y,z)∈dynamicalDomain d:=by
      change greenPotential d y 0<greenPotential d y z
      rw[greenPotential_zero_of_mem hd hy]
      exact greenPotential_pos_of_not_mem_filled hd hz
    have hNorm:‖globalPhi d hd y z‖=Real.exp (greenPotential d y z):=
      (globalChart d hd).phi_norm (y,z) hDom
    exact not_le.mpr (Real.exp_lt_exp.mp (hs.trans (hzL.trans_eq hNorm)))
  have hComp:∀j v,ell<‖v‖→‖v‖<u→
    J j (fn (f j) (H₁ j (globalChi d hd y v)))=
      fn (g j) (J j (H₁ j (globalChi d hd y v))):=by
    intro j v hvL hvU
    have hvRound:(y,v)∈dynamicalRound d:=by
      change Real.exp (greenPotential d y 0)<‖v‖
      rw[greenPotential_zero_of_mem hd hy,Real.exp_zero]
      exact hr.trans (hra.trans (haell.trans hvL))
    let z:=globalChi d hd y v
    have hzDom:(y,z)∈dynamicalDomain d:=(globalChart d hd).chi_maps (y,v) hvRound
    have hNorm:Real.exp (greenPotential d y z)=‖v‖:=by
      have hN:‖globalPhi d hd y z‖=Real.exp (greenPotential d y z):=
        (globalChart d hd).phi_norm (y,z) hzDom
      rw[show globalPhi d hd y z=v from (globalChart d hd).phi_chi (y,v) hvRound] at hN
      exact hN.symm
    obtain ⟨hEq,hEqNext⟩:=hShared j z (hvL.trans_eq hNorm.symm) (hNorm.trans_lt hvU)
    have hCap:Real.exp (greenPotential d y z)<Real.exp e:=hNorm.trans_lt (hvU.trans huE)
    have hEqJ:= (hCmp j).2.2.2 z hEq
    have hEqNextJ:= (hCmp j).2.2.2 (criticalIter d y z) hEqNext
    change J j (fn (f j) (H₁ j z))=fn (g j) (J j (H₁ j z))
    rw[hConj₁ j z (hCap₁ j z hCap),hEqNextJ,hEqJ,hConj₂ j z (hCap₂ j z hCap)]
  have hGerm:=actual_same_label_sequential_germ hd hy hQ₁ hQ₂ hγ hH₁0 hH₂0 hG0 hH0
    hHy₁ hHy₂ hGJ hH₁J hH₂I (fun j=>fn_nrm (by omega) hW h0 (f j))
    (fun j=>fn_nrm (by omega) hW h0 (g j)) hU₁ hU₂ hfD hgD hConj₁ hConj₂
    hr hra (haell.trans hellt) (htu.trans hub) hbS haell hellt htu hub hPow huPow
    huE huE hCap₁ hCap₂ hJ (fun j z _ _=>hJH j z) hComp
  exact hGerm.mono fun j hj=>actual_tan_eq_of_germ hW hConn h0 hj

end GeneralMultibrot.ActualPrimitiveTwoBandNestedCompatibility
