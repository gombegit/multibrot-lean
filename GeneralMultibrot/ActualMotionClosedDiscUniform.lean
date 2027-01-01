/- Uniform boundary modulus of the physical chart change follows from
the actual interior pseudo-hyperbolic bounds by radial limits. -/
module
public import GeneralMultibrot.ActualMotionClosedBasinCharts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ActualMotionDiskBoundary
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1600000

def closedConj {U V:Set ℂ}{z w:ℂ}(B:ClosedBasinDisc U z)(D:ClosedBasinDisc V w)
    (H:ℂ≃ₜℂ)(b:ℂ):ℂ :=
  invFunOn D.Ψ (closedBall 0 1) (H (B.Ψ b))

lemma closedConj_maps {U V:Set ℂ}{z w:ℂ}(B:ClosedBasinDisc U z)(D:ClosedBasinDisc V w)
    (H:ℂ≃ₜℂ)(hH:H '' U=V):
    MapsTo (closedConj B D H) (closedBall 0 1) (closedBall 0 1):=by
  intro b hb
  have hImg:H '' closure U=closure V:=by rw [H.image_closure,hH]
  have he:H (B.Ψ b)∈D.Ψ '' closedBall 0 1:=D.bij.image_eq.symm ▸ (hImg ▸ mem_image_of_mem _ (B.bij.mapsTo hb))
  exact invFunOn_mem he

lemma closedConj_equation {U V:Set ℂ}{z w:ℂ}(B:ClosedBasinDisc U z)(D:ClosedBasinDisc V w)
    (H:ℂ≃ₜℂ)(hH:H '' U=V){b:ℂ}(hb:b∈closedBall 0 1):
    D.Ψ (closedConj B D H b)=H (B.Ψ b):=by
  have hImg:H '' closure U=closure V:=by rw [H.image_closure,hH]
  have he:H (B.Ψ b)∈D.Ψ '' closedBall 0 1:=by rw [D.bij.image_eq,←hImg];exact mem_image_of_mem _ (B.bij.mapsTo hb)
  exact invFunOn_eq he

lemma closedConj_continuous {U V:Set ℂ}{z w:ℂ}(B:ClosedBasinDisc U z)(D:ClosedBasinDisc V w)
    (H:ℂ≃ₜℂ)(hH:H '' U=V):ContinuousOn (closedConj B D H) (closedBall 0 1):=by
  have hC:ContinuousOn (invFunOn D.Ψ (closedBall 0 1)) (closure V):=by
    rw [←D.bij.image_eq]
    exact D.cont.continuousOn_invFunOn_image_of_isCompact (isCompact_closedBall _ _) subset_rfl D.bij.injOn (by simp)
  have hImg:H '' closure U=closure V:=by rw [H.image_closure,hH]
  exact hC.comp (H.continuous.comp_continuousOn B.cont)
    (fun b hb=>hImg ▸ mem_image_of_mem _ (B.bij.mapsTo hb))

lemma closedConj_open_eq {U V:Set ℂ}{z w:ℂ}(B:ClosedBasinDisc U z)(D:ClosedBasinDisc V w)
    (H:ℂ≃ₜℂ)(hH:H '' U=V){b:ℂ}(hb:b∈ball 0 1):
    closedConj B D H b=D.φ (H (B.ψ b)):=by
  have he:H (B.ψ b)∈V:=hH ▸ mem_image_of_mem _ (B.ψbij.mapsTo hb)
  have hDb:D.φ (H (B.ψ b))∈ball 0 1:=D.normφ.mapsTo he
  apply D.bij.injOn (closedConj_maps B D H hH (ball_subset_closedBall hb)) (ball_subset_closedBall hDb)
  rw [closedConj_equation B D H hH (ball_subset_closedBall hb), B.eqOpen hb,D.eqOpen hDb,D.inv.2 he]

/-- Actual boundary chart correspondence with uniform continuity for
every genuine half-time motion and every genuine closed Riemann chart. -/
theorem actual_motion_closed_disk_uniform :
    ∀ ε:ℝ,0<ε→∃ δ:ℝ,0<δ∧∀ (M:Motion) (s:ℂ),‖s‖≤1/2→
      ∀ {U V:Set ℂ} {z w:ℂ},IsOpen U→Uᶜ.Nonempty→IsOpen V→
      ∀ (B:ClosedBasinDisc U z) (D:ClosedBasinDisc V w),M.H s '' U=V→
      ∀ p p':ℂ,‖p‖≤1/3→‖p'‖≤1/3→M.H s (B.Ψ p)=D.Ψ p'→
      ∀ x y:ℂ,‖x‖≤1→‖y‖≤1→‖x-y‖≤δ→
      ‖closedConj B D (M.H s) x-closedConj B D (M.H s) y‖≤ε:=by
  intro ε hε
  obtain ⟨δ,hδ,hU⟩:=actual_motion_disk_uniform ε hε
  refine ⟨δ,hδ,?_⟩
  intro M s hs U V z w hUo hUn hVo B D hMV p p' hp hp' hpp x y hx hy hxy
  have hpB:p∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (hp.trans_lt (by norm_num))
  have hpB':p'∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (hp'.trans_lt (by norm_num))
  rw [B.eqOpen hpB,D.eqOpen hpB'] at hpp
  let g:=closedConj B D (M.H s)
  have hgc:ContinuousOn g (closedBall 0 1):=closedConj_continuous B D (M.H s) hMV
  have hrad : ∀ a:ℂ, ‖a‖≤1→Tendsto (fun t:ℝ=>g ((t:ℂ)*a)) (𝓝[<] 1) (𝓝 (g a)):=by
    intro a ha
    have hin:Tendsto (fun t:ℝ=>(t:ℂ)*a) (𝓝[<] 1) (𝓝 a):=by
      simpa using ((continuous_ofReal.mul_const a).tendsto 1).mono_left nhdsWithin_le_nhds
    refine (hgc a (mem_closedBall_zero_iff.2 ha)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hin,?_⟩)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α:=ℝ))] with t ht
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)).trans (by simpa using ha)
  refine le_of_tendsto ((hrad x hx).sub (hrad y hy)).norm ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α:=ℝ))] with t ht
  have htB (a:ℂ)(ha:‖a‖≤1):‖(t:ℂ)*a‖<1:=by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_left ha ht.1.le).trans_lt (by simpa using ht.2)
  have htxy:‖(t:ℂ)*x-(t:ℂ)*y‖≤δ:=by
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)).trans (by simpa using hxy)
  dsimp [g]
  rw [closedConj_open_eq B D _ hMV (mem_ball_zero_iff.2 (htB x hx)),
      closedConj_open_eq B D _ hMV (mem_ball_zero_iff.2 (htB y hy))]
  exact hU M s hs hUo hUn hVo B.toBasinDisc D.toBasinDisc hMV p p' hp hp' hpp _ _ (htB x hx) (htB y hy) htxy

end GeneralMultibrot.ActualMotionQuasisymmetry
