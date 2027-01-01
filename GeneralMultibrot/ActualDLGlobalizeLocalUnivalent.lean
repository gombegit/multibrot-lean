/- A true locally univalent holomorphic phase tail around a compact
full physical little filled set admits a global homeomorphic
extension which is identity near infinity. Two analytic disk
extensions in the same conformal coordinate give the required
change without assuming local connectivity. -/
module
public import GeneralMultibrot.ActualAnalyticDiskQCExtension
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.ActualFineIslandLocalDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualAnalyticDiskQCExtension GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualDLGlobalizeLocalUnivalent
set_option maxHeartbeats 2400000

/-- A genuine global homeomorphism equals the given exact local
univalent holomorphic map on some open neighborhood of the full
compact set and is the identity outside a bounded disk. -/
theorem actual_globalize_local_univalent {K V:Set ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hV:IsOpen V)(hKV:K⊆V){F:ℂ→ℂ}(hF:DifferentiableOn ℂ F V)(hFi:InjOn F V):
    ∃H:ℂ≃ₜℂ,∃U:Set ℂ,IsOpen U∧K⊆U∧U⊆V∧EqOn H F U∧
      ∃ρ>0,∀z:ℂ,ρ≤‖z‖→H z=z:=by
  obtain ⟨O,hOo,hOc,hOb,hOf,hKO,hOV⟩:=actual_connected_full_neighborhood hK hKc hKf hKn hV hKV
  obtain ⟨z,hz⟩:=hKn.nonempty
  have hO_S:IsSimplyConnected O:=by
    have hh:=simply_connected_component_full_complement hOo hOb hOf (hKO hz)
    rwa[hOc.connectedComponentIn (hKO hz)] at hh
  obtain ⟨C⟩:=actual_disk_coordinates hOo hO_S hOb (hKO hz)
  obtain ⟨v,hv,hMax⟩:=hK.exists_isMaxOn hKn.nonempty (C.ψd.continuousOn.norm.mono hKO)
  let s:ℝ:=(‖C.ψ v‖+1)/2
  have hvN:‖C.ψ v‖<1:=mem_ball_zero_iff.1 (C.ψb.mapsTo (hKO hv))
  have hs:0<s:=by dsimp[s];linarith[norm_nonneg (C.ψ v)]
  have hs1:s<1:=by dsimp[s];linarith
  have hSmall(w:ℂ)(hw:w∈K):‖C.ψ w‖<s:=by
    have hh:=hMax hw
    change ‖C.ψ w‖≤‖C.ψ v‖ at hh
    dsimp[s];linarith
  let r:ℝ:=(1+s⁻¹)/2
  have hr:1<r:=by dsimp[r];linarith[(one_lt_inv₀ hs).2 hs1]
  have hsr:s*r<1:=by
    dsimp[r]
    have he:s*((1+s⁻¹)/2)=(s+1)/2:=by field_simp[hs.ne'] <;> ring
    rw[he];linarith
  let m:ℂ→ℂ:=fun w=>C.φ ((s:ℂ)*w)
  let n:ℂ→ℂ:=F∘m
  have hsC:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  have hScale:MapsTo (fun w:ℂ=>(s:ℂ)*w) (closedBall 0 r) (ball 0 1):=by
    intro w hw
    rw[mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hs.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hs.le).trans_lt hsr
  have hmO:MapsTo m (closedBall 0 r) O:=fun w hw=>C.φb.mapsTo (hScale hw)
  have hmd:DifferentiableOn ℂ m (closedBall 0 r):=C.φd.comp
    ((differentiableOn_const (s:ℂ)).mul differentiableOn_id) hScale
  have hmi:InjOn m (closedBall 0 r):=fun w hw w' hw' he=>
    mul_left_cancel₀ hsC (C.φb.injOn (hScale hw) (hScale hw') he)
  have hnd:DifferentiableOn ℂ n (closedBall 0 r):=hF.comp hmd (hmO.mono_right hOV)
  have hni:InjOn n (closedBall 0 r):=fun w hw w' hw' he=>
    hmi hw hw' (hFi (hOV (hmO hw)) (hOV (hmO hw')) he)
  have hMc:IsCompact (m '' closedBall 0 r):=(isCompact_closedBall _ _).image_of_continuousOn hmd.continuousOn
  have hNc:IsCompact (n '' closedBall 0 r):=(isCompact_closedBall _ _).image_of_continuousOn hnd.continuousOn
  obtain ⟨R,hR⟩:=hMc.isBounded.subset_ball (0:ℂ)
  obtain ⟨R',hR'⟩:=hNc.isBounded.subset_ball (0:ℂ)
  let ρ:=max 2 (max R R')
  have hρ:1<ρ:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hM:MapsTo m (ball 0 r) (ball 0 ρ):=fun w hw=>ball_subset_ball (by dsimp[ρ]; exact (le_max_left R R').trans (le_max_right (2:ℝ) (max R R'))) (hR (mem_image_of_mem _ (ball_subset_closedBall hw)))
  have hN:MapsTo n (ball 0 r) (ball 0 ρ):=fun w hw=>ball_subset_ball (by dsimp[ρ]; exact (le_max_right R R').trans (le_max_right (2:ℝ) (max R R'))) (hR' (mem_image_of_mem _ (ball_subset_closedBall hw)))
  obtain ⟨H₁,b₁,hH₁,hH₁in,hH₁out⟩:=actual_qc_analytic_disk_extension hr one_pos hρ
    (hmd.mono ball_subset_closedBall) (hmi.mono ball_subset_closedBall) hM
  obtain ⟨H₂,b₂,hH₂,hH₂in,hH₂out⟩:=actual_qc_analytic_disk_extension hr one_pos hρ
    (hnd.mono ball_subset_closedBall) (hni.mono ball_subset_closedBall) hN
  let J₁:=hH₁.1.1.homeomorph H₁
  let J₂:=hH₂.1.1.homeomorph H₂
  let H:=J₁.symm.trans J₂
  let U:=O∩C.ψ⁻¹'ball 0 s
  have hU:IsOpen U:=C.ψd.continuousOn.isOpen_inter_preimage hOo isOpen_ball
  have hKU:K⊆U:=fun w hw=>⟨hKO hw,mem_ball_zero_iff.2 (hSmall w hw)⟩
  have hH:EqOn H F U:=by
    intro w hw
    let u:=C.ψ w/(s:ℂ)
    have hu:‖u‖≤1:=by
      dsimp[u];rw[norm_div,norm_real,Real.norm_of_nonneg hs.le]
      exact (div_le_one hs).2 (mem_ball_zero_iff.1 hw.2).le
    have hMu:m u=w:=by
      dsimp[m,u];rw[mul_comm (s:ℂ),div_mul_cancel₀ _ hsC];exact C.left w hw.1
    have h1:J₁ u=w:=by
      change H₁ u=w
      have hh:=hH₁in u hu
      rw[ofReal_one,div_one] at hh
      exact hh.trans hMu
    have h2:J₂ u=F w:=by
      change H₂ u=F w
      have hh:=hH₂in u hu
      rw[ofReal_one,div_one] at hh
      exact hh.trans (congrArg F hMu)
    change J₂ (J₁.symm w)=F w
    have huEq:J₁.symm w=u:=J₁.injective (by rw[J₁.apply_symm_apply,h1])
    exact (congrArg J₂ huEq).trans h2
  refine ⟨H,U,hU,hKU,inter_subset_left.trans hOV,hH,ρ,zero_lt_one.trans hρ,fun w hw=>?_⟩
  have h1:J₁.symm w=w:=J₁.injective (by rw[J₁.apply_symm_apply];exact (hH₁out w hw).symm)
  change J₂ (J₁.symm w)=w
  rw[h1];exact hH₂out w hw

end GeneralMultibrot.ActualDLGlobalizeLocalUnivalent
