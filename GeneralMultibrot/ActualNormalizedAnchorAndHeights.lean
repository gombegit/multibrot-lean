/- Uniform actual normalized inner heights and anchor relative
height in EVERY containing funnel. The sibling diameter lower
bound bounds complete inner strip heights; the true critical-value
child gives an omitted physical ball for the outer funnel. The
anchor is measured logarithmically in each true normalized
ordinary exterior coordinate, not by a potentially misleading
Euclidean distance to an almost closed continuation pocket. -/
module
public import GeneralMultibrot.ActualSysHeightNearSibling
public import GeneralMultibrot.ActualOuterFunnelAnchorHeight
public import GeneralMultibrot.ActualBoundedFunnelCollar
public import GeneralMultibrot.ActualPhysicalCenterPacking
public import GeneralMultibrot.ActualPhaseAChildReservoir
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_normalized_anchor_and_heights {q:ℕ}(hq:2≤q)
    {m δ r ρ L:ℝ}(hm:0<m)(hδ:0<δ)(hr:0<r)(hr1:r<1)(hρ:1<ρ)
    (hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃H c:ℝ,0<H∧0<c∧c≤1/2∧∀(Z:Fin q→Set ℂ)
      (hZc:∀i,IsCompact (Z i))(hZconn:∀i,IsPreconnected (Z i))(hZf:∀i,IsPreconnected (Z i)ᶜ)
      (hZn:∀i,(Z i).Nontrivial)(hZd:Pairwise (Disjoint on Z))
      (hZD:∀i,Z i⊆ball (0:ℂ) 1)(hDia:∀i,δ≤Metric.diam (Z i))
      (i₀:Fin q)(hCrit:(0:ℂ)∈Z i₀)
      {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
      (A:Sys (ball (0:ℂ) 1\⋃i,Z i) (physicalF (ball (0:ℂ) 1) Z) P h)
      {φ θ:Fin q→ℂ→ℂ}(E:∀i,ExteriorPair (Z i) (φ i) (θ i))
      (B:∀i,UniversalEnd (ball (0:ℂ) 1\⋃j,Z j) (𝓝ˢ (Z i)) (θ i) (P (some i)) (h (some i)))
      (hM:∀i,m≤h (some i))
      {a:ℂ}(ha:‖a‖≤r)(hA:∀i,ρ≤‖θ i a‖),
      (∀i,h (some i)≤H)∧∀i,∀z∈S (h i/2),P i z=a→c≤z.im/h i:=by
  let H:=64*π*(2/δ+1/2)^2
  let t:=m/4
  let η:=Real.exp (-(32*π*L^2/t+1))
  let ε:=min (1/2) (η*δ/2)
  let C:=Real.log (max 2 (64/δ))
  let c₁:=Real.log ρ/(4*C)
  let c₂:=(-Real.log r)/(4*(-Real.log ε))
  let c:=min (1/2) (min c₁ c₂)
  have ht:0<t:=by dsimp[t];positivity
  have hη:0<η:=Real.exp_pos _
  have hε:0<ε:=lt_min (by norm_num) (by dsimp[η];positivity)
  have hε1:ε<1:=(min_le_left _ _).trans_lt (by norm_num)
  have hC:0<C:=Real.log_pos (one_lt_two.trans_le (le_max_left _ _))
  have hc₁:0<c₁:=div_pos (Real.log_pos hρ) (by positivity)
  have hc₂:0<c₂:=div_pos (neg_pos.2 (Real.log_neg hr hr1)) (by
    have H:=neg_pos.2 (Real.log_neg hε hε1);positivity)
  have hc:0<c:=lt_min (by norm_num) (lt_min hc₁ hc₂)
  refine ⟨H,c,by dsimp[H];positivity,hc,min_le_left _ _,?_⟩
  intro Z hZc hZconn hZf hZn hZd hZD hDia i₀ hCrit P h A φ θ E B hM a ha hA
  let Y:=ball (0:ℂ) 1\⋃i,Z i
  have hY:∀i,Y⊆(Z i)ᶜ:=fun i z hz he=>hz.2 (mem_iUnion.2 ⟨i,he⟩)
  refine ⟨?_,?_⟩
  · intro i
    let j:=childSuccessor hq i
    have hij:i≠j:=fun h=>childSuccessor_ne hq i h.symm
    obtain ⟨p,hp⟩:=(hZn j).nonempty
    have hpK:p∉Z i:=fun he=>disjoint_left.1 (hZd hij) he hp
    have hpY:p∉Y:=fun he=>he.2 (mem_iUnion.2 ⟨j,hp⟩)
    have hNear:∀a∈Z i,dist a p≤(2/δ)*Metric.diam (Z i):=by
      intro a ha
      have hDist:dist a p≤2:=by
        rw[dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [mem_ball_zero_iff.1 (hZD i ha),mem_ball_zero_iff.1 (hZD j hp)])
      exact hDist.trans (by
        calc
          2=(2/δ)*δ:=by field_simp
          _≤(2/δ)*Metric.diam (Z i):=mul_le_mul_of_nonneg_left (hDia i) (by positivity))
    exact actual_sys_height_near_sibling A (some i) (hZc i) (hZconn i) (hZn i)
      (hY i) (E i) (B i) hpK hpY (by positivity) hNear
  · have htHalf:t<h (some i₀)/2:=by dsimp[t];linarith[hM i₀]
    obtain ⟨W,hWJ,hW,hOrd,hSep⟩:=actual_sys_uniform_physical_collar A (some i₀) (hZc i₀)
      (hZconn i₀) (hZf i₀) (hZn i₀) (hY i₀) (E i₀) (B i₀) ht htHalf hL0 hL
    have hOmit:∀z∈S (h none/2),ε≤‖P none z‖:=by
      intro z hz
      have hw:P none z∉W:=by
        rw[hW]
        rintro (hK|⟨v,hv,he⟩)
        · exact hY i₀ ((A.af none).maps (CanonicalIdeal.half_sub (A.pos none) hz)) hK
        · have H':some i₀=none:=actual_sys_half_distinct A ⟨hv.1,hv.2.trans htHalf⟩ hz he
          cases H'
      have H:=actual_collar_external_center_separation hη hSep hCrit hw
      have H':η/2*δ≤dist (0:ℂ) (P none z):=(mul_le_mul_of_nonneg_left (hDia i₀) (by positivity :0≤η/2)).trans H
      rw[dist_zero_left] at H'
      exact (min_le_right _ _).trans (by convert H' using 1 <;> ring)
    rintro (_|i) z hz he
    · have H:=actual_outer_funnel_anchor_height (Y:=Y) (show Y⊆ball (0:ℂ) 1 from sdiff_subset)
        (A.af none) hε hε1 hr hr1 hOmit z hz (he.symm ▸ ha)
      have hR:c₂≤z.im/h none:=(le_div_iff₀ (A.pos none)).2 (by dsimp[c₂];convert H using 1 <;> ring)
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans hR
    · have H:=actual_inner_funnel_anchor_height (hZc i) (hZn i).nonempty (hZD i)
        (show Y⊆ball (0:ℂ) 1 from sdiff_subset) (hY i) (E i) (B i) hδ (hDia i) hρ z hz
        (he.symm ▸ hA i)
      have hR:c₁≤z.im/h (some i):=(le_div_iff₀ (A.pos (some i))).2 (by dsimp[c₁,C];convert H using 1 <;> ring)
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans hR

end GeneralMultibrot.ActualNormalizedFilledEnd
