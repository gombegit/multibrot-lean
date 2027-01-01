/- Same fixed-source principal/holomorphic return theorem for the
actual mated reference R f_a R⁻¹ and its literal Green coordinate
G_a ∘ R⁻¹. No assumption that external class is the polynomial class.
The compact support of the actual first-exit β is narrowed before
exterior Cauchy recovery. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedReferenceLocalReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
open GeneralMultibrot.ActualPrimitiveFixedReferenceGreenGaps
open GeneralMultibrot.ActualPrimitivePrincipalJointExterior
open GeneralMultibrot.ActualPrimitiveMatedReferenceLocalReturn
open GeneralMultibrot.ActualMRMTL2Operators
namespace GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
set_option autoImplicit false
set_option maxHeartbeats 4500000

def matedGreen (d:ℕ)(a:ℂ)(R:ℂ≃ₜℂ)(z:ℂ):ℝ:=greenPotential d a (R.symm z)

theorem matedGreen_nonneg {d:ℕ}(hd:2≤d)(a:ℂ)(R:ℂ≃ₜℂ)(z:ℂ):
    0≤matedGreen d a R z:=greenPotential_nonneg d hd a _

theorem matedGreen_continuous {d:ℕ}(hd:2≤d)(a:ℂ)(R:ℂ≃ₜℂ):
    Continuous (matedGreen d a R):=
  ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)).comp R.symm.continuous

theorem matedGreen_step {d:ℕ}(hd:2≤d)(a:ℂ)(R:ℂ≃ₜℂ)(z:ℂ):
    matedGreen d a R (conjugateIter d a R z)=(d:ℝ)*matedGreen d a R z:=by
  simp only[matedGreen,conjugateIter,R.symm_apply_apply,greenPotential_step d hd]

theorem matedGreen_iterate {d:ℕ}(hd:2≤d)(a:ℂ)(R:ℂ≃ₜℂ)(z:ℂ)(n:ℕ):
    matedGreen d a R ((conjugateIter d a R)^[n] z)=(d:ℝ)^n*matedGreen d a R z:=by
  induction n with
  |zero=>simp
  |succ n ih=>rw[iterate_succ_apply',matedGreen_step hd,ih,pow_succ];ring

theorem isCompact_matedGreenSet {d:ℕ}(hd:2≤d)(a:ℂ)(R:ℂ≃ₜℂ)
    {I:Set ℝ}(hI:IsCompact I):IsCompact {z:ℂ|matedGreen d a R z∈I}:=by
  have he:{z:ℂ|matedGreen d a R z∈I}=R '' {w:ℂ|greenPotential d a w∈I}:=by
    ext z
    constructor
    · intro hz;exact ⟨R.symm z,hz,R.apply_symm_apply z⟩
    · rintro ⟨w,hw,rfl⟩;simpa[matedGreen] using hw
  rw[he]
  exact (isCompact_greenSet hd a hI).image R.continuous

theorem actual_mated_green_seed_support {d:ℕ}(hd:2≤d)(a:ℂ)(R:ℂ≃ₜℂ)
    {b c:ℝ}{A K:Set ℂ}{α β:ℂ→ℂ}(g:C(K,ℂ))
    (hK:K⊆{z:ℂ|matedGreen d a R z∈Icc b c})
    (hT:Tower (conjugateIter d a R) A α (seedExt g) β):
    ∀z,β z≠0→matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c:=by
  intro z hz
  obtain ⟨n,hn,hSeed⟩:=actual_tower_nonzero_exit hT hz
  have hIn:(conjugateIter d a R)^[n] z∈K:=by
    by_contra hnot;exact hSeed (seedExt_out g hnot)
  have hBand:=hK hIn
  have hdR:1≤(d:ℝ):=by exact_mod_cast (by omega:1≤d)
  rcases Nat.eq_zero_or_pos n with rfl|hpos
  · exact Or.inr (by simpa using hBand)
  · left;refine ⟨matedGreen_nonneg hd a R z,?_⟩
    have hpow:(d:ℝ)≤(d:ℝ)^n:=by
      simpa only[pow_one] using pow_le_pow_right₀ hdR (by omega:1≤n)
    have hle:(d:ℝ)^n*matedGreen d a R z≤c:=by
      simpa only[matedGreen_iterate hd] using hBand.2
    apply (le_div_iff₀ (by positivity:(0:ℝ)<d)).2
    rw[mul_comm]
    exact (mul_le_mul_of_nonneg_right hpow (matedGreen_nonneg hd a R z)).trans hle

/-- Same two actual contours in the mated physical plane, compact
and at positive distance from the refined support. -/
theorem actual_mated_reference_two_contour_gaps {d:ℕ}(hd:2≤d)(a:ℂ)(R:ℂ≃ₜℂ)
    {b c h:ℝ}(h0:0<h)(hhb:h<b)(hbc:b≤c)(hcd:c<(d:ℝ)*h):
    ∃e r:ℝ,c/(d:ℝ)<e∧e<h∧0<r∧
      IsCompact {z:ℂ|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}∧
      IsCompact {z:ℂ|matedGreen d a R z=e∨matedGreen d a R z=(d:ℝ)*e}∧
      ∀z:ℂ,matedGreen d a R z=e∨matedGreen d a R z=(d:ℝ)*e→
        ∀w:ℂ,matedGreen d a R w∈Icc 0 (c/(d:ℝ))∪Icc b c → r≤‖w-z‖:=by
  obtain ⟨e,r₀,hce,heh,hr₀,hL₀,hC₀,hA₀,hSep₀⟩:=actual_two_green_contour_gaps hd a h0 hhb hbc hcd
  let L:={z:ℂ|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}
  let C:={z:ℂ|matedGreen d a R z=e∨matedGreen d a R z=(d:ℝ)*e}
  have hL:IsCompact L:=isCompact_matedGreenSet hd a R (isCompact_Icc.union isCompact_Icc)
  have hC:IsCompact C:=by
    change IsCompact ({z:ℂ|matedGreen d a R z∈({e}:Set ℝ)}∪
      {z:ℂ|matedGreen d a R z∈({(d:ℝ)*e}:Set ℝ)})
    exact (isCompact_matedGreenSet hd a R isCompact_singleton).union
      (isCompact_matedGreenSet hd a R isCompact_singleton)
  have hDis:C⊆Lᶜ:=by
    intro z hz hzL
    have he:=hSep₀ (R.symm z) hz (R.symm z) hzL
    rw[sub_self,norm_zero] at he;linarith
  obtain ⟨r,hr,hR⟩:=hC.exists_cthickening_subset_open hL.isClosed.isOpen_compl hDis
  refine ⟨e,r,hce,heh,hr,hL,hC,?_⟩
  intro z hz w hw
  by_contra hn
  exact (hR (closedBall_subset_cthickening hz r
    (by rw[mem_closedBall,dist_eq_norm];exact (lt_of_not_ge hn).le))) hw

/-- Integrated branch at fixed y: actual initially mated reference
R f_y R⁻¹, actual holomorphic return on its Green cap, holomorphic
seed on a strict fundamental band; choose actual principal solution,
get holomorphic conjugated degree-d return and joint exterior
holomorphic dependence on the complement of its refined support. -/
theorem actual_fixed_mated_green_reference_family
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {d:ℕ}(hd:2≤d)(a:ℂ){R:ℂ≃ₜℂ}{γ:BeltramiCoeff}(hR:IsQCAnalytic R γ)
    {b c h:ℝ}(h0:0<h)(hhb:h<b)(hbc:b≤c)(hcd:c<(d:ℝ)*h)
    (hQ:DifferentiableOn ℂ (conjugateIter d a R) {z:ℂ|matedGreen d a R z<h})
    {K:Set ℂ}(hK:IsCompact K)(hKB:K⊆{z:ℂ|matedGreen d a R z∈Icc b c})
    {P:Set E}(hP:IsOpen P):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀{μ:E→C(K,ℂ)},DifferentiableOn ℂ μ P→(∀p∈P,‖μ p‖<1)→
    ∃β:E→BeltramiCoeff,∃F:E→ℂ→ℂ,∃D:E→ℂ≃ₜℂ,
      (∀p∈P,IsPrincipalSolution (β p) (F p)∧(⇑(D p):ℂ→ℂ)=F p)∧
      (∀p∈P,DifferentiableOn ℂ ((D p)∘conjugateIter d a R∘(D p).symm)
        ((D p) '' {z:ℂ|matedGreen d a R z<h}))∧
      AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2)
        (P×ˢ({z:ℂ|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ)):=
by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro μ hμ hsmall
  let A:={z:ℂ|matedGreen d a R z<h}
  let L₀:={z:ℂ|matedGreen d a R z∈Icc 0 c}
  let L:={z:ℂ|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}
  have hA:IsOpen A:=isOpen_lt (matedGreen_continuous hd a R) continuous_const
  have hL₀:IsCompact L₀:=isCompact_matedGreenSet hd a R isCompact_Icc
  have hAL:A⊆L₀:=fun z hz=>⟨matedGreen_nonneg hd a R z,(lt_trans hz hhb).le.trans hbc⟩
  have hKL:K⊆L₀:=fun z hz=>⟨matedGreen_nonneg hd a R z,(hKB hz).2⟩
  obtain ⟨β,F,hβ,hF,hT,hSupp₀⟩:=actual_fixed_reference_principal
    (continuous_conjugateIter d a R).measurable hA.measurableSet hK hL₀ hAL hKL hμ hsmall
  have hL:IsCompact L:=isCompact_matedGreenSet hd a R (isCompact_Icc.union isCompact_Icc)
  have hSupp:∀p∈P,∀z∉L,(β p).μ z=0:=by
    intro p hp z hz
    by_contra hn
    exact hz (actual_mated_green_seed_support hd a R (μ p) hKB (hT p hp) z hn)
  classical
  let D(p:E):ℂ≃ₜℂ:=if hp:p∈P then (hF p hp).isQCAnalytic.1.1.homeomorph (F p) else Homeomorph.refl ℂ
  have hDF:∀p∈P,(⇑(D p):ℂ→ℂ)=F p:=by
    intro p hp;dsimp[D];rw[dite_eq_left hp];funext z;exact IsHomeomorph.homeomorph_apply _ _ _
  have hDQ:∀p∈P,IsQCAnalytic (D p) (β p):=fun p hp=>(hDF p hp).symm ▸ (hF p hp).isQCAnalytic
  refine ⟨β,F,D,fun p hp=>⟨hF p hp,hDF p hp⟩,?_,actual_principal_joint_exterior hP β F hF hβ hL hSupp⟩
  intro p hp
  exact actual_mated_local_invariant_conjugate hd hR (hDQ p hp) hA hQ (hT p hp)

end GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
