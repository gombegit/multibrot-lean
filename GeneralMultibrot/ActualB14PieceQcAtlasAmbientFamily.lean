/-  One genuine ambient correction for all finitely many collars
of the same normalized piece. It is built from a SINGLE simultaneous
normal-limit atlas and supports in pairwise disjoint physical images. -/
module
public import GeneralMultibrot.ActualB14PieceQcAtlasNormalFamily
public import GeneralMultibrot.ActualB14PieceQcFiniteCollarAmbient
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.OffOneInverseLimitTools
open GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3500000

theorem actual_eventual_simultaneous_atlas_ambient {ι:Type*}[Fintype ι]
    {W V K:Set ℂ}(hW:IsOpen W)(hV:IsOpen V)(hbV:IsBounded V)(hVW:closure V⊆W)
    (hK:IsCompact K)(hKV:K⊆V)
    (φ:ℕ→ι→ℂ→ℂ)(g:ι→ℂ→ℂ)(𝒰:Ultrafilter ℕ)
    (hφ:∀n i,DifferentiableOn ℂ (φ n i) W)(hg:∀i,DifferentiableOn ℂ (g i) W)
    (hi:∀i,InjOn (g i) W)(hDis:∀i j,i≠j→Disjoint (g i '' W) (g j '' W))
    (hConv:∀i,TendstoLocallyUniformlyOn (fun n=>φ n i) (g i) (𝒰:Filter ℕ) W):
    ∀ᶠ n in (𝒰:Filter ℕ),∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧β.K≤(2:ℝ)^Fintype.card ι∧
      (∀i w,w∈K→H (g i w)=φ n i w)∧
      (∀z,z∉⋃i,g i '' W→H z=z)∧
      (∀x y,dist x y/(2:ℝ)^Fintype.card ι≤dist (H x) (H y)∧
        dist (H x) (H y)≤(2:ℝ)^Fintype.card ι*dist x y):=by
  classical
  let S:=fun i:ι=>g i '' W
  have hPatch(i:ι):∃ε>0,∀m:ℂ→ℂ,DifferentiableOn ℂ m W→
      (∀w∈closure V,‖m w-g i w‖≤ε∧‖deriv m w-deriv (g i) w‖≤ε)→
      ∃Ω:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Ω b∧b.K≤2∧(∀w∈K,Ω (g i w)=m w)∧
      (∀z∉S i,Ω z=z)∧∀x y:ℂ,dist x y/2≤dist (Ω x) (Ω y)∧dist (Ω x) (Ω y)≤2*dist x y:=
    actual_local_analytic_collar_bilipschitz_correction hW hV hbV hVW hK hKV (hg i) (hi i)
      (fun z hz=>mem_image_of_mem _ (hVW hz))
  choose ε hε hP using hPatch
  have hev:∀ᶠ n in (𝒰:Filter ℕ),∀i w,w∈closure V→
      ‖φ n i w-g i w‖≤ε i∧‖deriv (φ n i) w-deriv (g i) w‖≤ε i:=by
    rw[Filter.eventually_all]
    intro i
    have he:=unif_of_compact hW (hConv i) hbV.isCompact_closure hVW (hε i)
    have hd:=unif_of_compact hW ((hConv i).deriv (Eventually.of_forall fun n=>hφ n i) hW)
      hbV.isCompact_closure hVW (hε i)
    filter_upwards[he,hd] with n hn hn' w hw
    exact ⟨by simpa only[dist_eq_norm,norm_sub_rev] using (hn w hw).le,
      by simpa only[Function.comp_apply,dist_eq_norm,norm_sub_rev] using (hn' w hw).le⟩
  filter_upwards[hev] with n hn
  have hEx(i:ι):∃H:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H b∧b.K≤2∧(∀w∈K,H (g i w)=φ n i w)∧
      (∀z∉S i,H z=z)∧∀x y:ℂ,dist x y/2≤dist (H x) (H y)∧dist (H x) (H y)≤2*dist x y:=by
    obtain ⟨Ω,b,hΩ,hb,hCap,hFix,hL⟩:=hP i (φ n i) (hφ n i) (hn i)
    let H:=hΩ.1.1.homeomorph Ω
    have he:⇑H=Ω:=by funext z;exact IsHomeomorph.homeomorph_apply _ _ _
    exact ⟨H,b,by rw[he];exact hΩ,hb,by simpa only[he] using hCap,
      by simpa only[he] using hFix,by simpa only[he] using hL⟩
  choose H β hH hβ hCap hFix hLip using hEx
  obtain ⟨F,b,hF,hBK,hFC,hFF,hFL⟩:=actual_bilipschitz_QC_disjoint_finite_patches S hDis g (φ n) K
    (fun i w hw=>mem_image_of_mem _ (hVW (subset_closure (hKV hw)))) H β hH hβ hFix hCap hLip Finset.univ
  refine ⟨F,b,hF,by simpa using hBK,fun i w hw=>hFC i (Finset.mem_univ _) w hw,?_,by simpa using hFL⟩
  intro z hz
  exact hFF z (fun i _ h=>hz (mem_iUnion.2 ⟨i,h⟩))

end GeneralMultibrot.ActualB14PieceQc
