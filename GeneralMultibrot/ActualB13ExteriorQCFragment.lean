/- Extend the actual exterior analytic germ using a reciprocal
analytic disk and an actual global QC disk extension. Compose
with a compact QC fragment to preserve ANY chosen compact set
of physical finite path data. All target values are literal; no
continuum mapping or global projection injectivity is presumed. -/
module
public import GeneralMultibrot.ActualB13ReciprocalAnalyticGerm
public import GeneralMultibrot.ActualAKLSAnnularQCFragment
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualAnalyticDiskQCExtension GeneralMultibrot.ActualAKLSInversionLocalQC
open GeneralMultibrot.ActualAKLSAnnularQCFragment GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualAKLSQCLocalDistortion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000

theorem actual_analytic_exterior_QC_extension {B:ℂ→ℂ}{R:ℝ}(hR:0<R)
    (hD:DifferentiableOn ℂ B {z:ℂ|R<‖z‖})(hI:InjOn B {z:ℂ|R<‖z‖})
    (hNe:∀z:ℂ,R<‖z‖→B z≠0)
    {k:ℂ}(hk:k≠0)(hRatio:Tendsto (fun z:ℂ=>B z/z) (cobounded ℂ) (𝓝 k)):
    ∃G:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G β∧
        ∃R'>0,∀z:ℂ,R'≤‖z‖→G z=B z:=by
  obtain ⟨hDer,hGd,hGi⟩:=actual_reciprocal_analytic_germ hR hD hI hNe hk hRatio
  let c:ℝ:=R⁻¹/3
  have hc:0<c:=by dsimp[c];positivity
  have hc0:(c:ℂ)≠0:=by exact_mod_cast hc.ne'
  let m:ℂ→ℂ:=fun z=>reciprocalGerm B ((c:ℂ)*z)
  have hM:MapsTo (fun z:ℂ=>(c:ℂ)*z) (closedBall 0 2) (ball 0 R⁻¹):=by
    intro z hz
    rw[mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hc.le]
    have h:=mem_closedBall_zero_iff.1 hz
    dsimp[c] at *
    nlinarith [mul_nonneg (inv_nonneg.2 hR.le) (show 0≤2-‖z‖ by linarith)]
  have hMo:MapsTo (fun z:ℂ=>(c:ℂ)*z) (ball 0 2) (ball 0 R⁻¹):=
    hM.mono_left ball_subset_closedBall
  have hmD:DifferentiableOn ℂ m (ball 0 2):=
    hGd.comp ((differentiableOn_const (c:ℂ)).mul differentiableOn_id) hMo
  have hmI:InjOn m (ball 0 2):=by
    intro z hz w hw he
    exact mul_left_cancel₀ hc0 (hGi (hMo hz) (hMo hw) he)
  have hmC:ContinuousOn m (closedBall 0 2):=
    hGd.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hM
  obtain ⟨z,hz,hMax⟩:=(isCompact_closedBall (0:ℂ) 2).exists_isMaxOn
    ⟨0,mem_closedBall_self (by norm_num)⟩ hmC.norm
  let ρ:=‖m z‖+c+1
  have hcρ:c<ρ:=by dsimp[ρ];linarith[norm_nonneg (m z)]
  have hMap:MapsTo m (ball 0 2) (ball 0 ρ):=by
    intro w hw
    rw[mem_ball_zero_iff]
    exact (hMax (ball_subset_closedBall hw)).trans_lt (by dsimp[ρ];linarith)
  obtain ⟨Ω,bΩ,hΩ,hΩin,hΩout⟩:=actual_qc_analytic_disk_extension
    (by norm_num:1<(2:ℝ)) hc hcρ hmD hmI hMap
  have hΩin':∀w:ℂ,‖w‖≤c→Ω w=reciprocalGerm B w:=by
    intro w hw
    rw[hΩin _ hw]
    change reciprocalGerm B ((c:ℂ)*(w/(c:ℂ)))=reciprocalGerm B w
    rw[mul_comm (c:ℂ),div_mul_cancel₀ _ hc0]
  have hΩ0:Ω 0=0:=by
    rw [hΩin' 0 (by simpa using hc.le)]
    simp [reciprocalGerm]
  obtain ⟨β,hβ,_,_⟩:=actual_inversion_conj_compact_QC hΩ hΩ0 (hc.trans hcρ) hΩout
  refine ⟨invConj Ω,β,hβ,c⁻¹,inv_pos.2 hc,?_⟩
  intro z hz
  have hz0:z≠0:=norm_pos_iff.1 ((inv_pos.2 hc).trans_le hz)
  have hi:‖z⁻¹‖≤c:=by
    rw[norm_inv,inv_le_comm₀ (norm_pos_iff.2 hz0) hc]
    exact hz
  simp[invConj,hΩin' _ hi,reciprocalGerm,inv_ne_zero hz0]

/-- A finite physical marked comparison may be prescribed on a
whole compact set, while installing the ACTUAL normalized
exterior map near infinity. -/
theorem actual_QC_compact_and_exterior_patch {F G:ℂ→ℂ}
    {βF βG:NoWanderingDomains.BeltramiCoeff}
    (hF:NoWanderingDomains.IsQCAnalytic F βF)
    (hG:NoWanderingDomains.IsQCAnalytic G βG)
    {K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)
    {B:ℂ→ℂ}{R:ℝ}(hB:∀z:ℂ,R≤‖z‖→G z=B z):
    ∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧
      (∃U:Set ℂ,IsOpen U∧K⊆U∧EqOn H F U)∧
      EqOn H F K∧∃R'>0,∀z:ℂ,R'≤‖z‖→H z=B z:=by
  let J:=hG.1.1.homeomorph G
  obtain ⟨βI,hI⟩:=hG.inverse_isQCAnalytic
  have hI':NoWanderingDomains.IsQCAnalytic J.symm βI:=hI
  obtain ⟨βQ,hQ,_⟩:=actual_qc_comp_bound hI' hF
  let Q:=J.symm∘F
  have hQ':NoWanderingDomains.IsQCAnalytic Q βQ:=hQ
  have hL:IsCompact (K∪Q '' K):=hK.union (hK.image hQ'.1.1.continuous)
  have hLn:(K∪Q '' K).Nonempty:=hKn.mono subset_union_left
  obtain ⟨p,hp,hMax⟩:=hL.exists_isMaxOn hLn continuous_norm.continuousOn
  let S:=1+‖p‖+|R|
  have hS:0<S:=by dsimp[S];linarith[norm_nonneg p,abs_nonneg R]
  have hLS:K∪Q '' K⊆ball 0 S:=by
    intro z hz
    exact mem_ball_zero_iff.2 ((hMax hz).trans_lt (by dsimp[S];linarith[abs_nonneg R]))
  obtain ⟨T,βT,hT,⟨U,hU,hKU,hEq⟩,t,ht,hTout⟩:=
    actual_disk_QC_fragment_radius hQ' hS hK hKn
      (subset_union_left.trans hLS) (subset_union_right.trans hLS)
  obtain ⟨β,hH,_⟩:=actual_qc_comp_bound hG hT
  refine ⟨G∘T,β,hH,⟨U,hU,hKU,?_⟩,?_,S,hS,?_⟩
  · intro z hz
    change G (T z)=F z
    rw[hEq hz]
    exact J.apply_symm_apply (F z)
  · intro z hz
    change G (T z)=F z
    rw[hEq (hKU hz)]
    exact J.apply_symm_apply (F z)
  · intro z hz
    change G (T z)=B z
    rw[hTout _ (ht.le.trans hz)]
    exact hB _ (le_trans (by dsimp[S];linarith[le_abs_self R,norm_nonneg p]) hz)

end GeneralMultibrot.ActualNormalizedFilledEnd
