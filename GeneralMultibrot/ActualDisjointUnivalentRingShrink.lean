/- A normal-family proof of the dynamic Grötzsch implication needed
for actual nonreturn times. Disjoint genuine images of one open ring
force inverse-chart images of the inner compact to shrink. No area
subtraction, empty-interior assumption or uniform injectivity across
parameter space is used. -/
module
public import GeneralMultibrot.UniformBoundedReturnShrinking
public import GeneralMultibrot.KoebeQuarter
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Hurwitz
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RayNormalFamily
namespace GeneralMultibrot.ActualDisjointUnivalentRingShrink
set_option maxHeartbeats 1500000

/-- Genuine univalent disk collar images cannot all overlap a fixed
point, hence normal limits of a bounded family with disjoint ring
images are necessarily constant. -/
theorem actual_disjoint_univalent_ring_images_shrink {W C:Set ℂ}
    (hWo:IsOpen W)(hWc:IsPreconnected W)(hC:IsCompact C)(hCW:C⊆W)
    (hRing:(W\C).Nonempty)(G:ℕ→ℂ→ℂ){M:ℝ}
    (hHol:∀n,DifferentiableOn ℂ (G n) W)(hInj:∀n,InjOn (G n) W)
    (hBound:∀n,∀w∈W,‖G n w‖≤M)
    (hDisj:Pairwise (fun i j=>Disjoint (G i '' (W\C)) (G j '' (W\C)))):
    ∀ε>0,∃N:ℕ,∀n≥N,∀x∈C,∀y∈C,dist (G n x) (G n y)<ε:=by
  intro ε hε
  by_contra! h
  choose m hm x hx y hy hDist using h
  obtain ⟨𝒰,h𝒰⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
  let F:ℕ→ℂ→ℂ:=fun i=>G (m i)
  obtain ⟨g,hg,hgl⟩:=montel (𝒰:=𝒰) (F:=F) hWo (by
    intro z hz
    obtain ⟨r,hr,hrW⟩:=Metric.isOpen_iff.mp hWo z hz
    exact ⟨r,hr,M,Eventually.of_forall fun i=>⟨(hHol (m i)).mono hrW,fun w hw=>hBound (m i) w (hrW hw)⟩⟩)
  have hNotConst:¬∃v:ℂ,∀w∈W,g w=v:=by
    rintro ⟨v,hv⟩
    have hUniform: TendstoUniformlyOn F g (𝒰:Filter ℕ) C:=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hWo).1 hgl C hCW hC
    rw [Metric.tendstoUniformlyOn_iff] at hUniform
    obtain ⟨i,hi⟩:=(hUniform (ε/2) (half_pos hε)).exists
    have hxi:dist (G (m i) (x i)) v<ε/2:=by
      simpa only [F,hv _ (hCW (hx i)),dist_comm] using hi (x i) (hx i)
    have hyi:dist (G (m i) (y i)) v<ε/2:=by
      simpa only [F,hv _ (hCW (hy i)),dist_comm] using hi (y i) (hy i)
    have hTri:=dist_triangle_right (G (m i) (x i)) (G (m i) (y i)) v
    linarith [hDist i]
  have hgInj:InjOn g W:=(TauCeti.hurwitz_injOn hWo hWc (Eventually.of_forall fun i=>hHol (m i)) hgl
    (Frequently.of_forall fun i=>hInj (m i))).resolve_right hNotConst
  obtain ⟨z,hz⟩:=hRing
  have hRingOpen:IsOpen (W\C):=hWo.sdiff hC.isClosed
  obtain ⟨r,hr,hrR⟩:=Metric.isOpen_iff.mp hRingOpen z hz
  have hzW:z∈W:=hz.1
  have hDeriv:0<‖deriv g z‖:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn hWo hg hgInj hzW)
  have hDerivT:Tendsto (fun i:ℕ=>deriv (F i) z) (𝒰:Filter ℕ) (𝓝 (deriv g z)):=
    (hgl.deriv (Eventually.of_forall fun i=>hHol (m i)) hWo).tendsto_at hzW
  let ρ:=r*‖deriv g z‖/16
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have hLarge:∀ᶠ i in (𝒰:Filter ℕ),‖deriv g z‖/2<‖deriv (F i) z‖:=
    hDerivT.norm.eventually (Ioi_mem_nhds (half_lt_self hDeriv))
  have hNear:∀ᶠ i in (𝒰:Filter ℕ),dist (F i z) (g z)<ρ:=
    (hgl.tendsto_at hzW).eventually (ball_mem_nhds _ hρ)
  have hBoth:∀ᶠ i in (𝒰:Filter ℕ),g z∈G (m i) '' (W\C):=by
    filter_upwards [hLarge,hNear] with i hD hN
    have hWsub:ball z r⊆W:=hrR.trans sdiff_subset
    have hK:=KoebeQuarter.quarter' hr ((hHol (m i)).mono hWsub) ((hInj (m i)).mono hWsub)
    have hBall:g z∈ball (G (m i) z) (r*‖deriv (G (m i)) z‖/4):=by
      apply mem_ball.2
      rw [dist_comm]
      change dist (F i z) (g z)<r*‖deriv (F i) z‖/4
      refine hN.trans ?_
      dsimp [ρ];nlinarith [mul_lt_mul_of_pos_left hD hr]
    exact image_mono hrR (hK hBall)
  obtain ⟨i,hi⟩:=hBoth.exists
  have hTail:∀ᶠ j in (𝒰:Filter ℕ),m i<j:= (eventually_gt_atTop (m i)).filter_mono h𝒰
  obtain ⟨j,hj,hij⟩:=(hBoth.and hTail).exists
  exact disjoint_left.1 (hDisj (ne_of_lt (hij.trans_le (hm j)))) hi hj

end GeneralMultibrot.ActualDisjointUnivalentRingShrink
