/- Actual central corrected funnel has uniform Euclidean inner and
outer room once the genuine measured canonical height and the genuine
low-band estimates are available. Both room bounds concern the same
physical compact K, including escaping original parameters. -/
module
public import GeneralMultibrot.ActualPrimitiveDirectFunnelGeometry
public import GeneralMultibrot.ActualPrimitiveUniformCollarGap
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
open GeneralMultibrot.ActualPrimitiveDirectFunnelGeometry
open GeneralMultibrot.ActualPrimitiveEndMarkHeight
open GeneralMultibrot.ActualPrimitiveUniformCollarGap
namespace GeneralMultibrot.ActualPrimitiveFunnelPhysicalRoom
set_option maxHeartbeats 2000000

theorem actual_uniform_central_funnel_room {ν s a t:ℝ}(hs:0<s)(ha:0<a)(has:a<s)
    (hν:4*s≤ν)(ht:0<t):
    ∃δ C:ℝ,0<δ∧0<C∧
    ∀{K U V X Y:Set ℂ}{P Q φ θ:ℂ→ℂ}{h k:ℝ},ν≤h→2*t≤k→
      IsCompact K→IsPreconnected K→K.Nonempty→0<Metric.diam K→
      IsOpen U→IsOpen V→IsBounded V→
      ExteriorPair K φ θ→
      (A:UniversalEnd Y (𝓝ˢ K) θ P h)→
      (B:UniversalEnd X (𝓝ˢ K) θ Q k)→X⊆Kᶜ→Y⊆Kᶜ→
      (∀z∈S h,∀w∈S h,z.im<h/2→w.im<h/2→P z=P w→∃n:ℤ,w=z+n)→
      (∀z∈S t,∀w∈S t,Q z=Q w→∃n:ℤ,w=z+n)→
      K∪Q ''S t⊆U→closure U⊆K∪P ''S a→V=K∪P ''S s→
      frontier V=(fun u:ℝ=>P ((u:ℂ)+(s:ℂ)*I)) '' Icc 0 1→
      closure U⊆V∧
      (∀x∈K,ball x (δ*Metric.diam K)⊆U)∧
      (∀x∈closure U,ball x (δ*Metric.diam K)⊆V)∧
      Metric.diam V≤C*Metric.diam K:=by
  obtain ⟨b,hb,hGap⟩:=actual_uniform_embedded_band_gap hs ha has (show 2*s<ν by linarith)
  let δ:=min b (collarRoom (t/2))
  let C:=8*upperExteriorLevel s
  have hδ:0<δ:=lt_min hb (collar_room_pos _)
  have hUpper:0<upperExteriorLevel s:=Real.exp_pos _
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨δ,C,hδ,hC,?_⟩
  intro K U V X Y P Q φ θ h k hh hk hK hConn hKn hD hU hV hVb E A B hX hY hFib hQfib hKU hLow hVeq hFr
  have hUV:closure U⊆V:=by
    rw[hVeq]
    exact hLow.trans (union_subset_union_right _ (image_mono (fun z hz=>⟨hz.1,hz.2.trans has⟩)))
  have hKsub:K⊆U:=subset_union_left.trans hKU
  have hKV:K⊆V:=hKsub.trans (subset_closure.trans hUV)
  obtain ⟨x,hx,hxy,hxyh,W,hW,hWex,hWfr,_⟩:=actual_complete_fixed_Jordan_collar
    hK hConn hKn hX E B (half_pos ht) (show t/2<k by linarith) (half_lt_self ht)
    (fun z hz w hw hz' hw' he=>hQfib _ ⟨hz.1,hz'⟩ _ ⟨hw.1,hw'⟩ he)
  have hWsub:W⊆U:=by
    intro z hz
    by_cases hzK:z∈K
    · exact hKsub hzK
    · have hImg:z∈Q '' S (t/2):=hWex.symm▸⟨hz,hzK⟩
      have hSub:S (t/2)⊆S t:=fun w hw=>⟨hw.1,hw.2.trans (half_lt_self ht)⟩
      exact hKU (Or.inr (image_mono hSub hImg))
  obtain ⟨_,hInner,_⟩:=actual_marked_collar_relative_room E B hX hK hD hW.jordan.isBounded hW.inner
    (half_pos ht) (show 4*(t/2)≤k by linarith) hWfr
  obtain ⟨_,_,hVDiam⟩:=actual_marked_collar_relative_room E A hY hK hD hVb hKV
    hs (hν.trans hh) hFr
  have hGapActual:∀x∈frontier V,∀y∈closure U,b*Metric.diam K≤dist y x:=
    fun x hx y hy=>hGap hh A.af hKV hVb hD hFib hY hFr x hx y (hLow hy)
  refine ⟨hUV,?_,?_,hVDiam⟩
  · intro z hz
    exact (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le)).trans
      ((hInner z hz).trans hWsub)
  · intro z hz w hw
    by_contra hwV
    have hPos:0<δ*Metric.diam K:=mul_pos hδ hD
    obtain ⟨q,hq,hqFr⟩:=(convex_ball z _).isPreconnected.inter_frontier_nonempty
      ⟨z,mem_ball_self hPos,hUV hz⟩ ⟨w,hw,hwV⟩
    have hB:=hGapActual q hqFr z hz
    rw[dist_comm z q] at hB
    have hLe:δ*Metric.diam K≤b*Metric.diam K:=mul_le_mul_of_nonneg_right (min_le_left _ _) hD.le
    exact (not_lt_of_ge (hLe.trans hB)) (mem_ball.1 hq)

end GeneralMultibrot.ActualPrimitiveFunnelPhysicalRoom
