/- Nondegenerate core radius of a uniformly bounded analytic power frame.
The lower bound does not require a lower bound on its normalized critical
value, nor a boundary model argument. If critical value is small, an
actual small disk is forward invariant by the same return. -/
module
public import GeneralMultibrot.FramedUnicriticalGerm
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
namespace GeneralMultibrot.ActualPrimitiveFramedCoreAnchors
set_option maxHeartbeats 2300000

theorem actual_uniform_framed_core_anchors {d:ℕ}(hd:2≤d)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1):
    ∃bK CK:ℝ,0<bK∧0<CK∧∀{F:ℂ→ℂ}(L:Frame d F)(h0:(0:ℂ)∈fill L),
      b≤‖deriv L.source.φ 0‖→‖deriv L.target.φ 0‖≤B→‖F 0‖≤C→
      L.U⊆L.target.φ ''closedBall (0:ℂ) ρ→
      fill L⊆closedBall (0:ℂ) CK∧(∃z∈fill L,bK≤‖z‖):=by
  let t:=min (1/2:ℝ) (b/(64*B))
  have ht:0<t:=lt_min (by norm_num) (div_pos hb (by positivity))
  have ht2:t≤1/2:=min_le_left _ _
  have ht1:t<1:=ht2.trans_lt (by norm_num)
  have htB:t≤b/(64*B):=min_le_right _ _
  let e:=b*t/8
  have he:0<e:=by dsimp[e];positivity
  let CK:=C+B/(1-ρ)^2
  have hCK:0<CK:=by dsimp[CK];positivity
  refine ⟨e/2,CK,half_pos he,hCK,?_⟩
  intro F L h0 hbL hBL hCL hNest
  let f:=L.source.φ
  let g:=L.target.φ
  have hF0:F 0∈fill L:=by
    intro k
    rw[←iterate_succ_apply]
    exact h0 (k+1)
  have hUpper:fill L⊆closedBall (0:ℂ) CK:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hNest (fill_sub_source L hz)
    have hwρ:‖w‖≤ρ:=mem_closedBall_zero_iff.1 hw
    have hw1:‖w‖<1:=hwρ.trans_lt hρ1
    have hg:=UnboundedKoebeGrowth.growth L.target.φd L.target.φb.injOn hw1
    have hDen:0<(1-ρ)^2:=pow_pos (sub_pos.2 hρ1) _
    have hfrac:‖deriv g 0‖*‖w‖/(1-‖w‖)^2≤B/(1-ρ)^2:=by
      refine div_le_div₀ hB.le ?_ hDen ?_
      · exact (mul_le_mul_of_nonneg_right hBL (norm_nonneg _)).trans
          (mul_le_of_le_one_right hB.le hw1.le)
      · exact pow_le_pow_left₀ (sub_nonneg.2 hρ1.le) (by linarith) _
    rw[mem_closedBall_zero_iff]
    calc ‖g w‖≤‖g w-g 0‖+‖g 0‖:=norm_le_norm_sub_add _ _
      _≤B/(1-ρ)^2+C:=add_le_add (hg.trans hfrac) (by change ‖L.target.φ 0‖≤C;rw[L.target.φ0];exact hCL)
      _=CK:=by dsimp[CK];ring
  refine ⟨hUpper,?_⟩
  by_cases hBig:e/2≤‖F 0‖
  · exact ⟨F 0,hF0,hBig⟩
  have htD:ball (0:ℂ) t⊆ball 0 1:=ball_subset_ball ht1.le
  have hQ:=KoebeQuarter.quarter' ht (L.source.φd.mono htD) (L.source.φb.injOn.mono htD)
  have hSmall:closedBall (0:ℂ) e⊆f ''ball 0 t:=by
    intro z hz
    apply hQ
    rw[L.source.φ0,mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.1 hz).trans_lt <| by
      have hh:=mul_le_mul_of_nonneg_left hbL ht.le
      dsimp[e];nlinarith
  have hSub:closedBall (0:ℂ) e⊆L.U:=hSmall.trans (by
    rintro _ ⟨w,hw,rfl⟩
    exact L.source.φb.mapsTo (htD hw))
  have hKeep:MapsTo F (closedBall (0:ℂ) e) (closedBall 0 e):=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hSmall hz
    let u:=L.ω*w^d
    have hu:‖u‖≤t^2:=by
      rw[norm_mul,L.phase,one_mul,norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le d).trans
        (pow_le_pow_of_le_one ht.le ht1.le hd)
    have hu1:‖u‖<1:=hu.trans_lt (by nlinarith)
    have hg:=UnboundedKoebeGrowth.growth L.target.φd L.target.φb.injOn hu1
    have hden:0<(1/2:ℝ)^2:=by norm_num
    have hu2:‖u‖≤1/2:=hu.trans (by nlinarith)
    have hh:‖deriv g 0‖*‖u‖/(1-‖u‖)^2≤4*B*t^2:=by
      calc
        _ ≤ B*t^2/(1/2:ℝ)^2 := div_le_div₀ (by positivity)
          (mul_le_mul hBL hu (norm_nonneg _) hB.le) hden
          (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        _ = _ := by ring
    have hSmallN:4*B*t^2≤e/2:=by
      have h1:= (le_div_iff₀ (show 0<64*B by positivity)).1 htB
      have h2:=mul_le_mul_of_nonneg_right h1 ht.le
      dsimp[e];nlinarith
    rw[mem_closedBall_zero_iff,L.power w (htD hw)]
    change ‖g u‖≤e
    have hβ:‖g 0‖<e/2:=by change ‖L.target.φ 0‖<e/2;rw[L.target.φ0];exact lt_of_not_ge hBig
    exact (norm_le_norm_sub_add (g u) (g 0)).trans
      ((add_le_add (hg.trans (hh.trans hSmallN)) hβ.le).trans_eq (by ring))
  have hDiskFill:closedBall (0:ℂ) e⊆fill L:=by
    intro z hz k
    exact hSub (hKeep.iterate k hz)
  refine ⟨(e:ℂ),hDiskFill (mem_closedBall_zero_iff.2 ?_),?_⟩
  · rw[Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  · rw[Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
    exact (half_lt_self he).le
end GeneralMultibrot.ActualPrimitiveFramedCoreAnchors
