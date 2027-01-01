/- Instantiate the abstract local-distortion Tube by the genuine
normalized marked Blaschke ambient collar family. Each physical
circle is bijective, and both forward and inverse true outer
coordinate germs are holomorphic. -/
module
public import GeneralMultibrot.ActualAKLSFullBlaschkeTubing
public import GeneralMultibrot.ActualAKLSBlaschkeSphere
public import GeneralMultibrot.ActualAKLSOneDiskLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualAKLSBlaschkeFamily GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualAKLSExtendedBlaschke GeneralMultibrot.ActualAKLSFamilyWide
open GeneralMultibrot.ActualAKLSFullBlaschkeTubing GeneralMultibrot.ActualAKLSBlaschkeSphere
open GeneralMultibrot.ActualAKLSOneDiskLift
namespace GeneralMultibrot.ActualAKLSPhysicalTube
set_option maxHeartbeats 2700000

theorem actual_physical_Blaschke_tube {d:ℕ}(hd:2 ≤ d){p s r ε Δ:ℝ}
    (hp:0 ≤ p)(hp₁:p < 1)(hps:p < s)(hs:s < 1)(hr:0 < r)(hε:0 < ε)
    (i:ReturnParams p){G:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hG:NoWanderingDomains.IsQCAnalytic G b)(hGK:b.K ≤ Δ)
    (hEq:∀w∈thickening ε {w:ℂ|s ≤ ‖w‖∧‖w‖ ≤ 1},G w=familyCollar d p i w)
    (hFix:∀z:ℂ,‖z‖ ≤ r → G z=z):
    ∃T:Tube s r Δ,
      (T.A '' sphere (0:ℂ) 1=sphere 0 1)∧
      (∀w∈sphere (0:ℂ) 1,T.A w=familyCollar d p i w)∧
      (∀w∈sphere (0:ℂ) 1,markedBlaschke d i.1.1 i.1.2 (T.A w)=w^d):=by
  let A:=hG.1.1.homeomorph G
  have hAeq:⇑A=G:=by funext z;exact IsHomeomorph.homeomorph_apply _ _ _
  have hA:NoWanderingDomains.IsQCAnalytic A b:=hAeq.symm ▸ hG
  have hAfix(z:ℂ)(hz:‖z‖ ≤ r):A z=z:=by rw [hAeq];exact hFix z hz
  have hA0:A 0=0:=hAfix 0 (by simpa using hr.le)
  let C:={w:ℂ|s ≤ ‖w‖∧‖w‖ ≤ 1}
  have hCsub:C⊆thickening ε C:=self_subset_thickening hε _
  have hS: sphere (0:ℂ) 1⊆C:=fun w hw=>by
    change s ≤ ‖w‖∧‖w‖ ≤ 1
    rw [mem_sphere_zero_iff_norm.1 hw];exact ⟨hs.le,le_rfl⟩
  have hAEq(w:ℂ)(hw:w∈sphere (0:ℂ) 1):A w=familyCollar d p i w:=by
    rw [hAeq]
    exact hEq w (hCsub (hS hw))
  have hU:=familyParam_critical_norm i
  have hη:=familyParam_unit p i
  have hUρ:‖i.1.1‖^d ≤ p^d:=pow_le_pow_left₀ (norm_nonneg _) hU d
  have hρ:=pow_nonneg hp d
  have hρ₁:p^d < 1:=pow_lt_one₀ hp hp₁ (by omega:d ≠ 0)
  obtain ⟨hAS,hAD⟩:=actual_full_collar_homeomorph_disk (by omega:0 < d) hρ hρ₁ hUρ hη A hA0 hAEq
  have hCjoint:∀w∈C,(i,w)∈wideFamilyRegion d p:=fun w hw=>
    actual_fullFamily_ring_subset (by omega:0 < d) hp hps hs ⟨mem_univ _,hw⟩
  have hEo: IsOpen (extendedDomain d (p^d) i.1.1 i.1.2):=
    (actual_wideFamily_open_cont (by omega:0 < d) hp hp₁).1.preimage (continuous_const.prodMk continuous_id)
  have hEd:=actual_extended_collar_holo (by omega:0 < d) hρ hρ₁ hUρ hη
  let V:={w:ℂ|s < ‖w‖∧‖w‖ < 1}
  have hV:IsOpen V:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAV:DifferentiableOn ℂ A V:=by
    intro w hw
    have hwC:w∈C:=⟨hw.1.le,hw.2.le⟩
    have hwE:w∈extendedDomain d (p^d) i.1.1 i.1.2:=hCjoint w hwC
    have hHol:=hEd.differentiableAt (hEo.mem_nhds hwE)
    have hEE:markedCollar d i.1.1 i.1.2=ᶠ[𝓝 w] A:=by
      filter_upwards [isOpen_thickening.mem_nhds (hCsub hwC)] with v hv
      rw [hAeq]
      exact (hEq v hv).symm
    exact (hHol.congr_of_eventuallyEq hEE.symm).differentiableWithinAt
  have hInv: DifferentiableOn ℂ A.symm (A '' V):=by
    have hI:=hAV.invFunOn hV A.injective.injOn
    apply hI.congr
    rintro z ⟨v,hv,rfl⟩
    exact (A.symm_apply_apply v).trans (A.injective.injOn.leftInvOn_invFunOn hv).symm
  let T:Tube s r Δ:=⟨A,b,hA,hGK,hAfix,hAD,
    fun z h₁ h₂=>hAV.differentiableAt (hV.mem_nhds ⟨h₁,h₂⟩),
    fun z h₁ h₂=>hInv.differentiableAt ((A.isOpenMap _ hV).mem_nhds
      ⟨A.symm z,⟨h₁,h₂⟩,A.apply_symm_apply z⟩)⟩
  refine ⟨T,hAS.image_eq,hAEq,?_⟩
  intro w hw
  change markedBlaschke d i.1.1 i.1.2 (A w)=w^d
  rw [hAEq w hw]
  exact actual_extended_collar_equation (by omega:0 < d) hρ hρ₁ hUρ hη
    (hCjoint w (hS hw))

theorem actual_uniform_physical_Blaschke_tubes {d:ℕ}(hd:2 ≤ d)
    {p:ℝ}(hp:0 ≤ p)(hp₁:p < 1):
    ∃s∈Ioo p 1,∃r∈Ioo (s^d) 1,∃Δ ≥ 1,∀i:ReturnParams p,
      ∃T:Tube s r Δ,
      (T.A '' sphere (0:ℂ) 1=sphere 0 1)∧
      (∀w∈sphere (0:ℂ) 1,T.A w=familyCollar d p i w)∧
      (∀w∈sphere (0:ℂ) 1,markedBlaschke d i.1.1 i.1.2 (T.A w)=w^d):=by
  obtain ⟨s,hs,r,hr,ε,hε,Δ,hΔ,h⟩:=actual_uniform_full_Blaschke_tubing hd hp hp₁
  refine ⟨s,hs,r,hr,Δ,hΔ,?_⟩
  intro i
  obtain ⟨G,b,hG,hGK,hEq,hFix⟩:=h i
  have hr₀:0 < r:=(pow_pos (hp.trans_lt hs.1) d).trans hr.1
  exact actual_physical_Blaschke_tube hd hp hp₁ hs.1 hs.2 hr₀ hε i hG hGK hEq hFix

end GeneralMultibrot.ActualAKLSPhysicalTube
