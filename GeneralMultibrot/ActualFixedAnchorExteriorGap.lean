/- Uniform exclusion of a fixed actual parent anchor from a
child's ordinary exterior collar. The full child pockets are included
in the argument, not removed or replaced by a model. -/
module
public import GeneralMultibrot.ActualExteriorPowerComparison
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem select_uniform_fixed_gap_radius {R₀ Rchild M:ℝ}
    (hR₀:1<R₀)(hChild:1<Rchild):
    ∃m:ℕ,0<m∧M≤R₀^m∧∃ρ:ℝ,1<ρ∧ρ<R₀∧ρ<Rchild∧ρ^m<Rchild:=by
  obtain ⟨k,hk⟩:=((tendsto_pow_atTop_atTop_of_one_lt hR₀).eventually (eventually_gt_atTop M)).exists
  let m:=k+1
  have hM:M≤R₀^m:=hk.le.trans (pow_le_pow_right₀ hR₀.le (Nat.le_succ k))
  have hm:0<m:=by dsimp[m];omega
  have hPow:Continuous (fun x:ℝ=>x^m):=continuous_pow _
  have hStart:(1:ℝ)^m<Rchild:=by simpa using hChild
  have hEv:∀ᶠ ρ:ℝ in 𝓝[>] (1:ℝ),1<ρ∧ρ<R₀∧ρ<Rchild∧ρ^m<Rchild:=by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hR₀),
      nhdsWithin_le_nhds (Iio_mem_nhds hChild),
      nhdsWithin_le_nhds (hPow.continuousAt.eventually_lt_const hStart)] with ρ h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨ρ,hρ,hρ₀,hρC,hρP⟩:=hEv.exists
  exact ⟨m,hm,hM,ρ,hρ,hρ₀,hρC,hρP⟩

theorem actual_fixed_anchor_exterior_gap {A B DA DB:Set ℂ}{φA θA φB θB:ℂ → ℂ}
    (hA:IsCompact A)(hB:IsCompact B)(hAn:A.Nonempty)
    (EA:ExteriorPair A φA θA)(EB:ExteriorPair B φB θB)
    {F:ℂ → ℂ}(hF:Differentiable ℂ F)(hMap:MapsTo F A B)
    {R₀ Rchild ρ:ℝ}(hR₀:1<R₀)(hChild:1<Rchild)(hρ:1<ρ)
    (hρ₀:ρ<R₀)(hρC:ρ<Rchild){m:ℕ}(hm:0<m)(hρP:ρ^m<Rchild)
    (hBound:∀z:ℂ,ordinaryNorm A θA z≤R₀ → ordinaryNorm B θB (F z)≤R₀^m)
    (hDA:roundInside A θA Rchild⊆DA)(hDB:roundInside B θB Rchild⊆DB)
    (hDis:Disjoint DA DB){z:ℂ}(hfix:F z=z):
    z∉A∧ρ≤‖θA z‖:=by
  have hh:ρ≤ordinaryNorm A θA z:=by
    by_contra! h
    have h1:ordinaryNorm A θA z<Rchild:=h.trans hρC
    have hDAz:z∈DA:=hDA (by rwa [ordinaryNorm_roundInside_eq hChild])
    have hP:=actual_exterior_power_comparison hA hB EA EB hF hMap hR₀ hAn hBound
      z (h.trans hρ₀).le
    rw [hfix] at hP
    have h2:ordinaryNorm B θB z<Rchild:=hP.trans_lt
      ((pow_le_pow_left₀ (zero_le_one.trans (ordinaryNorm_ge_one EA _)) h.le m).trans_lt hρP)
    have hDBz:z∈DB:=hDB (by rwa [ordinaryNorm_roundInside_eq hChild])
    exact disjoint_left.1 hDis hDAz hDBz
  have hNot:z∉A:=by intro H;rw [ordinaryNorm,if_pos H] at hh;exact (not_le.2 hρ) hh
  rw [ordinaryNorm,if_neg hNot] at hh
  exact ⟨hNot,hh⟩

theorem actual_child_exterior_bound_from_parent {K A B U:Set ℂ}
    {φK θK φA θA φB θB:ℂ → ℂ}
    (hK:IsCompact K)(hKn:K.Nontrivial)
    (hA:IsCompact A)(hB:IsCompact B)(hBn:B.Nonempty)
    (hAK:A⊆K)(hBK:B⊆K)
    (EK:ExteriorPair K φK θK)(EA:ExteriorPair A φA θA)(EB:ExteriorPair B φB θB)
    {F:ℂ → ℂ}{Rparent R₀ R δ:ℝ}(hR₀:1<R₀)(hRparent:R₀<Rparent)
    (hR:0<R)(hδ:0<δ)
    (hD:δ*Metric.diam K≤Metric.diam B)
    (hU:roundInside K θK Rparent⊆U)
    (hBound:∀z:ℂ,∀s:ℝ,0<s → K⊆closedBall z s → ∀w∈U,dist (F w) z≤s*R):
    ∀z:ℂ,ordinaryNorm A θA z≤R₀ → 
      ordinaryNorm B θB (F z)≤max 2 (32*R/δ):=by
  intro z hz
  have hRparent1:1<Rparent:=hR₀.trans hRparent
  have hza:z∈roundInside A θA Rparent:=by
    rw [ordinaryNorm_roundInside_eq hRparent1]
    exact hz.trans_lt hRparent
  have hzU:z∈U:=hU (actual_round_inside_mono hA hAK EA EK hza)
  obtain ⟨p,hp⟩:=hBn
  let s:=Metric.diam K
  have hs:0<s:=Metric.diam_pos hKn hK.isBounded
  have hBall:K⊆closedBall p s:=fun w hw=>mem_closedBall.2 (Metric.dist_le_diam_of_mem hK.isBounded hw (hBK hp))
  have hDist:dist (F z) p≤s*R:=hBound p s hs hBall z hzU
  by_cases h:F z∈B
  · rw [ordinaryNorm,if_pos h];exact one_le_two.trans (le_max_left _ _)
  · rw [ordinaryNorm,if_neg h]
    have hBdiam:0<Metric.diam B:=(mul_pos hδ hs).trans_le hD
    have H:=actual_exterior_norm_upper_from_diameter EB hp hBdiam h
    refine H.trans (max_le_max le_rfl ?_)
    have hRatio:32*dist (F z) p/Metric.diam B≤32*R/δ:=by
      calc
        _≤32*(s*R)/Metric.diam B:=div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hDist (by norm_num)) hBdiam.le
        _≤32*(s*R)/(δ*s):=div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hs) hD
        _=32*R/δ:=by field_simp [hδ.ne',hs.ne'] <;>ring
    exact hRatio

end GeneralMultibrot.ActualCircleEnergySeparation
