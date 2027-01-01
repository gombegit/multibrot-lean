/-  Normal limits of the genuine physical collar parametrizations.
Each noncollapsed limit stays univalent, and distinct limiting
collars are disjoint (Hurwitz), not merely disjoint compact cores. -/
module
public import GeneralMultibrot.OffOneInverseLimitTools
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Hurwitz
public import GeneralMultibrot.ActualB13LiteralAnnularPie
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.OffOneInverseLimitTools
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3500000

theorem actual_noncollapsed_disjoint_collar_normal_family {ι:Type*}
    {W C:Set ℂ}(hWo:IsOpen W)(hWc:IsPreconnected W)(hC:IsCompact C)(hCW:C⊆W)
    {R s:ℝ}(hs:0<s)(φ:ℕ→ι→ℂ→ℂ)
    (hHol:∀n i,DifferentiableOn ℂ (φ n i) W)(hInj:∀n i,InjOn (φ n i) W)
    (hBnd:∀n i w,w∈W→‖φ n i w‖≤R)(hBig:∀n i,s≤diam (φ n i '' C))
    (hDis:∀n i j,i≠j→Disjoint (φ n i '' W) (φ n j '' W))
    (𝒰:Ultrafilter ℕ):∃g:ι→ℂ→ℂ,
    (∀i,TendstoLocallyUniformlyOn (fun n=>φ n i) (g i) (𝒰:Filter ℕ) W)∧
    (∀i,DifferentiableOn ℂ (g i) W)∧(∀i,InjOn (g i) W)∧
    (∀i j,i≠j→Disjoint (g i '' W) (g j '' W)):=by
  classical
  have hMontel(i:ι):∃f:ℂ→ℂ,TendstoLocallyUniformlyOn (fun n=>φ n i) f (𝒰:Filter ℕ) W∧
      DifferentiableOn ℂ f W∧∀w∈W,‖f w‖≤R:=
    montel hWo (Eventually.of_forall fun n=>⟨hHol n i,hBnd n i⟩)
  choose g hg hgd hgR using hMontel
  have hNot(i:ι):¬∃v:ℂ,∀w∈W,g i w=v:=by
    rintro ⟨v,hv⟩
    obtain ⟨n,hn⟩:=(unif_of_compact hWo (hg i) hC hCW (show 0<s/4 by positivity)).exists
    have hSmall:diam (φ n i '' C)≤s/2:=Metric.diam_le_of_forall_dist_le (by positivity) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have hx':dist (v:ℂ) (φ n i x)<s/4:=by simpa only[hv _ (hCW hx)] using hn x hx
      have hy':dist (v:ℂ) (φ n i y)<s/4:=by simpa only[hv _ (hCW hy)] using hn y hy
      have he:=dist_triangle (φ n i x) v (φ n i y)
      rw[dist_comm (φ n i x) v] at he
      linarith)
    linarith[hBig n i]
  have hgi:∀i,InjOn (g i) W:=fun i=>(TauCeti.hurwitz_injOn hWo hWc
    (Eventually.of_forall fun n=>hHol n i) (hg i) (Frequently.of_forall fun n=>hInj n i)).resolve_right (hNot i)
  have hD(i:ι)(x:ℂ)(hx:x∈W):deriv (g i) x≠0:=ProperExterior.deriv_ne_zero_of_injOn hWo (hgd i) (hgi i) hx
  refine ⟨g,hg,hgd,hgi,?_⟩
  intro i j hij
  apply disjoint_left.2
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hyEq⟩
  obtain ⟨δ,hδ,hx'⟩:=hurwitz hWo (Eventually.of_forall fun n=>hHol n i) (hg i) hx (hD i x hx) one_pos
  obtain ⟨δ',hδ',hy'⟩:=hurwitz hWo (Eventually.of_forall fun n=>hHol n j) (hg j) hy (hD j y hy) one_pos
  obtain ⟨n,hn,hn'⟩:=(hx'.and hy').exists
  have hzI:g i x∈φ n i '' W:=image_mono inter_subset_right (hn (mem_ball_self hδ))
  have hzJ:g i x∈φ n j '' W:=hyEq ▸ image_mono inter_subset_right (hn' (mem_ball_self hδ'))
  exact disjoint_left.1 (hDis n i j hij) hzI hzJ

/-- True local uniform convergence of analytic collars also gives
uniform C¹ closeness on every fixed compact band. -/
theorem actual_atlas_eventual_C1 {ι:Type*}[Finite ι]
    {W V:Set ℂ}(hWo:IsOpen W)(hV:IsCompact V)(hVW:V⊆W)
    {φ:ℕ→ι→ℂ→ℂ}{g:ι→ℂ→ℂ}(𝒰:Ultrafilter ℕ)
    (hHol:∀n i,DifferentiableOn ℂ (φ n i) W)
    (hConv:∀i,TendstoLocallyUniformlyOn (fun n=>φ n i) (g i) (𝒰:Filter ℕ) W)
    {ε:ℝ}(hε:0<ε):∀ᶠ n in (𝒰:Filter ℕ),∀i w,w∈V→
      ‖φ n i w-g i w‖≤ε∧‖deriv (φ n i) w-deriv (g i) w‖≤ε:=by
  rw[Filter.eventually_all]
  intro i
  have h1:=unif_of_compact hWo (hConv i) hV hVW hε
  have h2:=unif_of_compact hWo ((hConv i).deriv (Eventually.of_forall fun n=>hHol n i) hWo) hV hVW hε
  filter_upwards[h1,h2] with n hn hn' w hw
  exact ⟨by simpa only[dist_eq_norm,norm_sub_rev] using (hn w hw).le,
    by simpa only[Function.comp_apply,dist_eq_norm,norm_sub_rev] using (hn' w hw).le⟩

end GeneralMultibrot.ActualB14PieceQc
