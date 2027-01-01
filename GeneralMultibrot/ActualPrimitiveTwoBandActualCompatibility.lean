/- Exact two-band compatibility for the actual constructed fixed-label
projector families (one larger output restricted to the same
literal smaller Tan domain). All high exterior/low cap comparisons
and common physical inverse branches are derived; scalar residual
or equality is not assumed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveTwoBandCompatibilityEventual
public import GeneralMultibrot.ActualPrimitiveTwoBandSharedPhysicalData
public import GeneralMultibrot.ActualPrimitiveTwoBandExactCutoffs
public import GeneralMultibrot.ActualPrimitiveCommonMarkedCapRoom
public import GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveTwoBandSharedPhysicalData
open GeneralMultibrot.ActualPrimitiveTwoBandExactCutoffs
open GeneralMultibrot.ActualPrimitiveCommonMarkedCapRoom
open GeneralMultibrot.ActualPrimitiveTwoBandCompatibilityEventual
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveTwoBandActualCompatibility
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_two_band_actual_compatibility
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {a' a b₁ b₂ c₁ c₂ e E:ℝ}
    (ha':0<a')(haa:a'<a)
    (ha:a<max c₁ c₂/(d:ℝ))
    (hcb₁:b₁<c₁)(hcb₂:b₂<c₂)
    (hGap:max c₁ c₂/(d:ℝ)<e)(heE:e<E)(heB:e<min b₁ b₂)
    {X:Set ℂ}{r:ℝ}(hr:0<r)
    {f₁ f₂:ℕ→ℂ→ℂ}{f₀:ℂ→ℂ}
    {M₁ M₂:ℕ→ℂ→ℂ}{Φ₁ Φ₂ J₁ J₂ L₁ L₂:ℕ→ℂ≃ₜℂ}
    {βΦ₁ βΦ₂ κ₁ κ₂:ℕ→BeltramiCoeff}
    (hΦQ₁:∀j,IsQCAnalytic (Φ₁ j) (βΦ₁ j))
    (hΦQ₂:∀j,IsQCAnalytic (Φ₂ j) (βΦ₂ j))
    (hJQ₁:∀j,IsQCAnalytic (J₁ j) (κ₁ j))
    (hJQ₂:∀j,IsQCAnalytic (J₂ j) (κ₂ j))
    (hJ₁0:∀j,J₁ j 0=0)(hJ₂0:∀j,J₂ j 0=0)
    (hHy₁:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J₁ j) z)
    (hHy₂:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J₂ j) z)
    (hJ₁:∀z,Joint (fun j=>⇑(J₁ j)) H z)
    (hJ₂:∀z,Joint (fun j=>⇑(J₂ j)) H z)
    (hJ₂I:∀z,Joint (fun j=>⇑(J₂ j).symm) H.symm z)
    (hΦ₁J:∀z,Joint (fun j=>⇑(Φ₁ j)) id z)
    (hΦ₂I:∀z,Joint (fun j=>⇑(Φ₂ j).symm) id z)
    {χ₁ χ₂:ℂ→ℝ}
    (hEq:∀j,EqOn (f₁ j) (f₂ j) X)
    (hDisk:∀z,matedGreen d y H z∈Icc a' c₂→closedBall z r⊆X)
    (hM₁:∀j z,matedGreen d y H z∈Icc a' c₁→f₁ j (M₁ j z)=f₀ z)
    (hM₂:∀j z,matedGreen d y H z∈Icc a' c₂→
      ∀w∈closedBall z r,f₂ j w=f₀ z→w=M₂ j z)
    (hMlim:TendstoUniformlyOn M₁ id atTop {z:ℂ|matedGreen d y H z∈Icc a' c₁})
    (hΦ₁:∀j z,Φ₁ j z=z+χ₁ z •(M₁ j z-z))
    (hΦ₂:∀j z,Φ₂ j z=z+χ₂ z •(M₂ j z-z))
    (hLow:∀z,matedGreen d y H z≤a'→χ₁ z=0∧χ₂ z=0)
    (hCut:∀z,matedGreen d y H z≤min b₁ b₂→χ₁ z=χ₂ z)
    (hHigh₁:∀z,c₁≤matedGreen d y H z→χ₁ z=0)
    (hHigh₂:∀z,c₂≤matedGreen d y H z→χ₂ z=0)
    (hL₁:∀j z,L₁ j (J₁ j z)=Φ₁ j (H z))
    (hL₂:∀j z,L₂ j (J₂ j z)=Φ₂ j (H z))
    (hLhol₁:∀j,DifferentiableOn ℂ (L₁ j)
      (J₁ j '' {z:ℂ|c₁/(d:ℝ)<greenPotential d y z}))
    (hLhol₂:∀j,DifferentiableOn ℂ (L₂ j)
      (J₂ j '' {z:ℂ|c₂/(d:ℝ)<greenPotential d y z})):
    let W:={z:ℂ|matedGreen d y H z<E}
    ∀{F G:ℕ→Tan d W},
      (∀j z,J₁ j z∈W→fn (F j) (J₁ j z)=J₁ j (criticalIter d y z))→
      (∀j z,J₂ j z∈W→fn (G j) (J₂ j z)=J₂ j (criticalIter d y z))→
      ∀ᶠ j in atTop,F j=G j:=by
  dsimp only
  let W:={z:ℂ|matedGreen d y H z<E}
  intro F G hConj₁ hConj₂
  let c:=max c₁ c₂
  have hd0:0<(d:ℝ):=by positivity
  have hc:0<c:=by
    have haa0:0<a:=ha'.trans haa
    have hPos:0<c/(d:ℝ):=haa0.trans ha
    exact (div_pos_iff_of_pos_right hd0).1 hPos
  have he:0<e:=(div_pos hc hd0).trans hGap
  obtain ⟨r₀,a₀,ell,t,u,b,S,s,l,v,hr₀,hra,haell,hellt,htu,hub,hbS,hPow,huPow,
      huE,hcs,hsl,hlv,hve,hsell,hL,hV,hcl⟩:=
    actual_two_band_exact_cutoffs hd hc he (by rw[mul_comm];exact (div_lt_iff₀ hd0).1 hGap)
  have hShared:=actual_two_band_shared_physical_data hd H haa (ha.trans (hcs.trans hsl)) hsl hlv
    (hve.le.trans heB.le) hcb₁ hcb₂ hcl hr hEq hDisk hM₁ hM₂ hMlim hΦ₁ hΦ₂
    hLow hCut hHigh₁ hHigh₂
  have hLowEv:∀ᶠ j in atTop,∀z,greenPotential d y z≤s→Φ₁ j (H z)=Φ₂ j (H z):=
    hShared.mono fun j hj=>hj.1
  have hSharedEv:∀ᶠ j in atTop,∀z,ell<Real.exp (greenPotential d y z)→
      Real.exp (greenPotential d y z)<u→
      Φ₁ j (H z)=Φ₂ j (H z)∧
      Φ₁ j (H (criticalIter d y z))=Φ₂ j (H (criticalIter d y z)):=by
    filter_upwards[hShared] with j hj z hz₁ hz₂
    apply hj.2 z
    · apply Real.exp_lt_exp.mp
      rwa[hL]
    · apply Real.exp_lt_exp.mp
      rwa[hV]
  let Ψ₁:ℕ→ℂ≃ₜℂ:=fun j=>H.trans (Φ₁ j)
  let Ψ₂:ℕ→ℂ≃ₜℂ:=fun j=>H.trans (Φ₂ j)
  have hΨQ₁:∀j,∃β:BeltramiCoeff,IsQCAnalytic (Ψ₁ j) β:=fun j=>by
    obtain ⟨β,hβ⟩:=qc_comp (hΦQ₁ j) hH
    exact ⟨β,hβ⟩
  have hΨQ₂:∀j,∃β:BeltramiCoeff,IsQCAnalytic (Ψ₂ j) β:=fun j=>by
    obtain ⟨β,hβ⟩:=qc_comp (hΦQ₂ j) hH
    exact ⟨β,hβ⟩
  choose β₁ hβ₁ using hΨQ₁
  choose β₂ hβ₂ using hΨQ₂
  have hτ0:matedGreen d y H (H 0)=0:=by simp[matedGreen,greenPotential_zero_of_mem hd hy]
  have hΨ₁0:∀j,Ψ₁ j 0=0:=by
    intro j
    change Φ₁ j (H 0)=0
    rw[hΦ₁,(hLow _ (hτ0.symm ▸ ha'.le)).1,zero_smul,add_zero,hH0]
  have hΨ₂0:∀j,Ψ₂ j 0=0:=by
    intro j
    change Φ₂ j (H 0)=0
    rw[hΦ₂,(hLow _ (hτ0.symm ▸ ha'.le)).2,zero_smul,add_zero,hH0]
  have hΨ₁J:∀z,Joint (fun j=>⇑(Ψ₁ j)) H z:=by
    intro z
    exact (hΦ₁J (H z)).at tendsto_fst (H.continuous.continuousAt.tendsto.comp tendsto_snd)
  have hΨ₂I:∀z,Joint (fun j=>⇑(Ψ₂ j).symm) H.symm z:=by
    intro z
    exact H.symm.continuous.continuousAt.tendsto.comp (hΦ₂I z)
  have hHol₁:∀j,DifferentiableOn ℂ (L₁ j) (J₁ j '' {z|s<greenPotential d y z}):=by
    intro j
    apply (hLhol₁ j).mono
    apply image_mono
    intro z hz
    exact (((div_le_div_of_nonneg_right (le_max_left _ _) hd0.le).trans_lt hcs).trans hz)
  have hHol₂:∀j,DifferentiableOn ℂ (L₂ j) (J₂ j '' {z|s<greenPotential d y z}):=by
    intro j
    apply (hLhol₂ j).mono
    apply image_mono
    intro z hz
    exact (((div_le_div_of_nonneg_right (le_max_right _ _) hd0.le).trans_lt hcs).trans hz)
  obtain ⟨hWo,hWs,hWb,hWc,hWcl,hWz⟩:=actual_mated_open_cap hd hy H (he.trans heE)
  have hConn:IsPreconnected W:=hWs.isPathConnected.isConnected.isPreconnected
  have hCap₁:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d y z)<Real.exp e→J₁ j z∈W:=by
    filter_upwards[actual_common_marked_cap_room hd (y:=y) hJ₁ heE] with j hj z hz
    exact hj z (Real.exp_lt_exp.mp hz).le
  have hCap₂:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d y z)<Real.exp e→J₂ j z∈W:=by
    filter_upwards[actual_common_marked_cap_room hd (y:=y) hJ₂ heE] with j hj z hz
    exact hj z (Real.exp_lt_exp.mp hz).le
  exact actual_two_band_nested_compatibility_eventual hd hy hH hH0
    hJQ₁ hJQ₂ hβ₁ hβ₂ hJ₁0 hJ₂0 hΨ₁0 hΨ₂0 hHy₁ hHy₂
    hJ₁ hJ₂ hJ₂I hΨ₁J hΨ₂I hL₁ hL₂
    hWo hConn (hH0 ▸ hWz) (fun _=>hWo) (fun _=>hWo)
    (fun j=>(fn_diff (F j)).1) (fun j=>(fn_diff (G j)).1)
    hConj₁ hConj₂ hr₀ hra haell hellt htu hub hbS hPow huPow huE
    hCap₁ hCap₂ hsell hLowEv hHol₁ hHol₂ hSharedEv
end GeneralMultibrot.ActualPrimitiveTwoBandActualCompatibility
