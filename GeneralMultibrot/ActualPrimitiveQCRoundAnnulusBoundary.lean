/- Reconstructed actual unit-circle approach of a local QC round annular chart:
bounded Beltrami collar straightening + Jordan Carathéodory +
holomorphic annular reflection. No assertion of local connectivity
of the original filled continuum. The MRMT image of the artificial
round unit disk alone has a Jordan boundary. -/
module
public import GeneralMultibrot.ActualALLocalQCCollarStraightening
public import GeneralMultibrot.ActualALJordanExteriorBoundary
public import GeneralMultibrot.ActualALRoundCollarReflection
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Ball.Exterior

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped Real
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualALLocalQCCollarStraightening
open GeneralMultibrot.ActualALJordanExteriorBoundary GeneralMultibrot.ActualALRoundCollarReflection
noncomputable section
namespace GeneralMultibrot.ActualPrimitiveQCRoundAnnulusBoundary
set_option maxHeartbeats 2600000

theorem actual_QC_round_annulus_boundary {a:ℝ}(ha:0<a){G:ℂ→ℂ}
    (hG:MapsTo G (roundAnnulus a) exterior)
    (hLow:∀ε>0,∃R>1,∀w∈roundAnnulus a,‖w‖<R→‖G w‖<Real.exp ε)
    {κ:ℝ}(hκ:κ<1)(hκ0:0≤κ)
    (hRatio:∀ᵐ z:ℂ,z∈roundAnnulus a→‖beltrami G z‖≤κ)
    (hLocal:∀z∈roundAnnulus a,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 z]G):
    ∀q:ℂ,‖q‖=1→∃v:ℂ,‖v‖=1∧Tendsto G (𝓝[roundAnnulus a] q) (𝓝 v):=by
  let A:=Real.exp (2*Real.pi*a)
  have hA:1<A:=Real.one_lt_exp_iff.2 (by positivity)
  let U:=roundAnnulus a
  have hEo:IsOpen exterior:=isOpen_lt continuous_const continuous_norm
  have hUo:IsOpen U:=hEo.inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨H,b,hH,hHol⟩:=actual_local_QC_collar_straightens hUo hκ hκ0
    hRatio hLocal
  let K:=H '' closedBall (0:ℂ) 1
  have hK:IsCompact K:=(isCompact_closedBall _ _).image H.continuous
  have hKc:IsPreconnected K:=(convex_closedBall (0:ℂ) 1).isPreconnected.image H H.continuous.continuousOn
  have hext:exterior=(closedBall (0:ℂ) 1)ᶜ:=by ext z;simp[exterior,not_le,mem_closedBall_zero_iff]
  have hKf:IsPreconnected Kᶜ:=by
    rw[show Kᶜ=H '' (closedBall (0:ℂ) 1)ᶜ from (H.image_compl _).symm]
    exact (TauCeti.isPathConnected_compl_closedBall (by simp[Complex.rank_real_complex]) (0:ℂ) 1).isConnected.isPreconnected.image H H.continuous.continuousOn
  have hKn:K.Nontrivial:=by
    refine ⟨H 0,mem_image_of_mem _ (mem_closedBall_self zero_le_one),H 1,mem_image_of_mem _ (by simp),fun he=>zero_ne_one (H.injective he)⟩
  have h0K:H 0∈interior K:=by
    rw[show interior K=H '' interior (closedBall (0:ℂ) 1) from (H.image_interior _).symm]
    exact mem_image_of_mem _ (interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self one_pos))
  have hFr:frontier K=H '' sphere (0:ℂ) 1:=by
    rw[show frontier K=H '' frontier (closedBall (0:ℂ) 1) from (H.image_frontier _).symm,frontier_closedBall]
    norm_num
  have hJ:TauCeti.IsJordanCurve (frontier K):=by
    rw[hFr];exact (TauCeti.isJordanCurve_sphere (0:ℂ) one_pos).image H.continuous.continuousOn H.injective.injOn
  obtain ⟨φ,θ,E,hBoundary⟩:=actual_jordan_exterior_pair_boundary hK hKc hKf hKn h0K hJ
  have hHE:∀z:ℂ,H z∈Kᶜ↔z∈exterior:=by
    intro z;rw[hext]
    constructor
    · intro hz h;exact hz (mem_image_of_mem _ h)
    · intro hz h;obtain ⟨y,hy,he⟩:=h;exact hz (H.injective he ▸ hy)
  have hNearR(R:ℝ)(hR:1<R):
      ∃δ>0,∀w∈exterior,‖w‖<Real.exp δ→‖H.symm (φ w)‖<R:=by
    let O:=H '' ball (0:ℂ) R
    have hOo:IsOpen O:=H.isOpenMap _ isOpen_ball
    have hKO:K⊆O:=image_mono (closedBall_subset_ball hR)
    obtain ⟨δ,hδ,hL⟩:=E.low hOo hKO
    refine ⟨δ,hδ,fun w hw hwδ=>?_⟩
    obtain ⟨v,hv,he⟩:=hL w hw hwδ
    have he':H.symm (φ w)=v:=by rw[←he,H.symm_apply_apply]
    rw[he'];exact mem_ball_zero_iff.mp hv
  obtain ⟨δ,hδ,hD⟩:=hNearR A hA
  let h:=δ/(4*Real.pi)
  have hh:0<h:=div_pos hδ (by positivity)
  have hΔ:2*Real.pi*h<δ:=by
    dsimp[h]
    have he:2*Real.pi*(δ/(4*Real.pi))=δ/2:=by field_simp [Real.pi_ne_zero];ring
    rw[he];linarith
  have hP:MapsTo φ (roundAnnulus h) (H '' U):=by
    intro w hw
    let z:=H.symm (φ w)
    have hHz:H z=φ w:=H.apply_symm_apply _
    have hzext:z∈exterior:=(hHE z).mp (hHz.symm ▸ E.phi_maps hw.1)
    have hz2:‖z‖<A:=hD w hw.1 (hw.2.trans (Real.exp_lt_exp.mpr hΔ))
    exact ⟨z,⟨hzext,hz2⟩,hHz⟩
  let g:=G∘H.symm∘φ
  have gd:DifferentiableOn ℂ g (roundAnnulus h):=hHol.comp (E.phi_diff.mono (fun _ hw=>hw.1)) hP
  have gOut:∀w∈roundAnnulus h,1<‖g w‖:=by
    intro w hw
    have hm:=hP hw
    obtain ⟨v,hv,hev⟩:=hm
    have he:H.symm (φ w)=v:=by rw[←hev,H.symm_apply_apply]
    change 1<‖G (H.symm (φ w))‖
    exact hG (show H.symm (φ w)∈U by rwa[he])
  have gLow:∀ε>0,∃η>0,∀z∈verticalStrip h,z.re<η→‖g (annularExp z)‖<Real.exp ε:=by
    intro ε hε
    obtain ⟨R,hR,hL⟩:=hLow ε hε
    obtain ⟨a,ha,hA⟩:=hNearR R hR
    refine ⟨a/(2*Real.pi),div_pos ha (by positivity),fun z hz hzη=>?_⟩
    have hN:‖annularExp z‖<Real.exp a:=by
      rw[annularExp,norm_exp,show ((2*(Real.pi:ℂ))*z).re=2*Real.pi*z.re by simp,Real.exp_lt_exp]
      exact (mul_comm z.re _).symm ▸ (lt_div_iff₀ (by positivity:0<2*Real.pi)).mp hzη
    have hExt:annularExp z∈exterior:=(annularExp_maps hz).1
    have hm:=hP (annularExp_maps hz)
    obtain ⟨v,hv,hev⟩:=hm
    have he:H.symm (φ (annularExp z))=v:=by rw[←hev,H.symm_apply_apply]
    change ‖G (H.symm (φ (annularExp z)))‖<Real.exp ε
    exact hL _ (show H.symm (φ (annularExp z))∈U by rwa[he]) (hA _ hExt hN)
  intro q hq
  have hQ:H q∈frontier K:=hFr.symm ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hq)
  obtain ⟨u,hu,hθ⟩:=hBoundary (H q) hQ
  obtain ⟨v,hv,hg⟩:=actual_holomorphic_round_collar_lower_limit hh gd gOut gLow hu
  have hHt:Tendsto H (𝓝[roundAnnulus a] q) (𝓝[Kᶜ] (H q)):=tendsto_nhdsWithin_iff.mpr
    ⟨H.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,(show ∀ᶠ z in 𝓝[roundAnnulus a] q,z∈roundAnnulus a from self_mem_nhdsWithin).mono fun z hz=>(hHE z).mpr hz.1⟩
  have ht0:Tendsto (θ∘H) (𝓝[roundAnnulus a] q) (𝓝 u):=hθ.comp hHt
  have hSmall:∀ᶠ z in 𝓝[roundAnnulus a] q,θ (H z)∈roundAnnulus h:=by
    have hExp:1<Real.exp (2*Real.pi*h):=Real.one_lt_exp_iff.mpr (by positivity)
    have he:=E.near (hK.isClosed.closure_eq ▸ hQ.1) hExp
    filter_upwards [(H.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually he,
      self_mem_nhdsWithin] with z hz hzE
    exact ⟨E.theta_maps ((hHE z).mpr hzE.1),hz ((hHE z).mpr hzE.1)⟩
  refine ⟨v,hv,?_⟩
  have ht:Tendsto (θ∘H) (𝓝[roundAnnulus a] q) (𝓝[roundAnnulus h] u):=tendsto_nhdsWithin_iff.mpr ⟨ht0,hSmall⟩
  apply (hg.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change g (θ (H z))=G z
  change G (H.symm (φ (θ (H z))))=G z
  rw[E.right _ ((hHE z).mpr hz.1),H.symm_apply_apply]

end GeneralMultibrot.ActualPrimitiveQCRoundAnnulusBoundary
