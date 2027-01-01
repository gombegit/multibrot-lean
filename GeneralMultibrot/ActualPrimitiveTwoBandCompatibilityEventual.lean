/- Cofinal variant of the exact two-band normalized comparison.
Common cap placement and exact shared inverse branch are obtained
cofinally from actual compactness; pass to a single tail, with all
data and both marked maps reindexed together. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveTwoBandNestedCompatibility
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveTwoBandNestedCompatibility
namespace GeneralMultibrot.ActualPrimitiveTwoBandCompatibilityEventual
set_option autoImplicit false
set_option maxHeartbeats 2500000
theorem actual_two_band_nested_compatibility_eventual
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
    (hCap₁:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d y z)<Real.exp e→H₁ j z∈U₁ j)
    (hCap₂:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d y z)<Real.exp e→H₂ j z∈U₂ j)
    {s:ℝ}(hs:Real.exp s<ell)
    (hLow:∀ᶠ j in atTop,∀z,greenPotential d y z≤s→Ψ₁ j z=Ψ₂ j z)
    (hHol₁:∀j,DifferentiableOn ℂ (L₁ j) (H₁ j '' {z|s<greenPotential d y z}))
    (hHol₂:∀j,DifferentiableOn ℂ (L₂ j) (H₂ j '' {z|s<greenPotential d y z}))
    (hShared:∀ᶠ j in atTop,∀z,ell<Real.exp (greenPotential d y z)→
      Real.exp (greenPotential d y z)<u→
      Ψ₁ j z=Ψ₂ j z ∧ Ψ₁ j (criticalIter d y z)=Ψ₂ j (criticalIter d y z)):
    ∀ᶠ j in atTop,f j=g j :=by
  have hAll:=hCap₁.and (hCap₂.and (hLow.and hShared))
  obtain ⟨N,hN⟩:=eventually_atTop.1 hAll
  let σ:ℕ→ℕ:=fun n=>n+N
  have hσ:Tendsto σ atTop atTop:=tendsto_add_atTop_nat N
  have hNN(j:ℕ):N≤σ j:=by dsimp[σ];omega
  have reindex {F:ℕ→ℂ→ℂ}{G:ℂ→ℂ}(hJ:∀z,Joint F G z):
      ∀z,Joint (fun j=>F (σ j)) G z:=
    fun z=>(hJ z).at (hσ.comp tendsto_fst) tendsto_snd
  have hTail:=actual_two_band_nested_compatibility_seq hd hy hH hH0
    (fun j=>hQ₁ (σ j)) (fun j=>hQ₂ (σ j)) (fun j=>hΨQ₁ (σ j)) (fun j=>hΨQ₂ (σ j))
    (fun j=>hH₁0 (σ j)) (fun j=>hH₂0 (σ j)) (fun j=>hΨ₁0 (σ j)) (fun j=>hΨ₂0 (σ j))
    (fun j=>hHy₁ (σ j)) (fun j=>hHy₂ (σ j))
    (reindex hH₁J) (reindex hH₂J) (reindex hH₂I) (reindex hΨ₁J) (reindex hΨ₂I)
    (fun j=>hL₁ (σ j)) (fun j=>hL₂ (σ j)) hW hConn h0
    (fun j=>hU₁ (σ j)) (fun j=>hU₂ (σ j)) (fun j=>hfD (σ j)) (fun j=>hgD (σ j))
    (fun j=>hConj₁ (σ j)) (fun j=>hConj₂ (σ j))
    hr hra haell hellt htu hub hbS hPow huPow huE
    (fun j=>(hN _ (hNN j)).1) (fun j=>(hN _ (hNN j)).2.1) hs
    (fun j=>(hN _ (hNN j)).2.2.1) (fun j=>hHol₁ (σ j)) (fun j=>hHol₂ (σ j))
    (fun j=>(hN _ (hNN j)).2.2.2)
  obtain ⟨m,hm⟩:=eventually_atTop.1 hTail
  apply eventually_atTop.2
  refine ⟨m+N,?_⟩
  intro j hj
  have he:σ (j-N)=j:=by dsimp[σ];omega
  have hj' :m≤j-N:=by omega
  simpa only[he] using hm (j-N) hj'
end GeneralMultibrot.ActualPrimitiveTwoBandCompatibilityEventual
