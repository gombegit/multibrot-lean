/- Compact class graph over a connected model: local holomorphic root
counts glue, without a global scalar residual or a globally injective
tuning map. The actual class-zero equality and overlap order compatibility
are precise analytic inputs, not derived by compactness. -/
module
public import GeneralMultibrot.ActualPrimitiveSimpleLeafZeroLimit
public import GeneralMultibrot.ActualPrimitiveCompactFiberKernel
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function TauCeti
open scoped Classical
open GeneralMultibrot.ActualPrimitiveSimpleLeafZeroLimit
namespace GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {Y:Type*} [TopologicalSpace Y] [T2Space Y]

/-- A true local scalar chart. The same weight is assigned to each
zero in every chart; an overlap identity up to a nonvanishing analytic
unit is a sufficient way to establish order compatibility. -/
structure LocalResidual (G:Set (Y × ℂ))(m:Y→ℂ→ℕ)(y:Y)(z:ℂ) where
  r:ℝ
  rpos:0<r
  F:Y→ℂ→ℂ
  ana:AnalyticOnNhd ℂ (F y) (closedBall z r)
  root:F y z=0
  sole:∀w∈closedBall z r,F y w=0→w=z
  modelOrder:analyticOrderNatAt (F y) z=m y z
  nearby:∀ᶠ u in 𝓝 y,AnalyticOnNhd ℂ (F u) (closedBall z r)∧
    (∀w∈closedBall z r,F u w=0↔w∈Fiber G u)∧
    ∀w∈closedBall z r,w∈Fiber G u→analyticOrderNatAt (F u) w=m u w
  modelZero:∀w∈closedBall z r,F y w=0↔w∈Fiber G y
  conv:∀s,0<s→s≤r→TendstoUniformlyOn F (F y) (𝓝 y) (sphere z s)

theorem actual_local_residual_conservation {G:Set (Y × ℂ)}{m:Y→ℂ→ℕ}
    (hL:∀y z,z∈Fiber G y→Nonempty (LocalResidual G m y z)):
    LocalConservation G m:=by
  intro y z hz
  obtain ⟨A⟩:=hL y z hz
  refine ⟨A.r,A.rpos,?_,?_⟩
  · intro w hw hwb
    exact A.sole w (ball_subset_closedBall hwb) ((A.modelZero w (ball_subset_closedBall hwb)).2 hw)
  · intro s hs hsr
    have hBall:closedBall z s⊆closedBall z A.r:=closedBall_subset_closedBall hsr
    have hAna:AnalyticOnNhd ℂ (A.F y) (closedBall z s):=A.ana.mono hBall
    have hNe:∀w∈sphere z s,A.F y w≠0:=by
      intro w hw he
      exact ne_of_mem_sphere hw hs.ne' (A.sole w (hBall (sphere_subset_closedBall hw)) he)
    obtain ⟨δ,hδ,hδmin⟩:=TauCeti.exists_pos_le_norm_of_mem_sphere
      (hAna.continuousOn.mono sphere_subset_closedBall) hNe
    have hConv:= (Metric.tendstoUniformlyOn_iff.1 (A.conv s hs hsr)) δ hδ
    filter_upwards[hConv,A.nearby] with u hu hnu
    have hR:∀w∈sphere z s,‖A.F y w-A.F u w‖<‖A.F y w‖:=fun w hw=>
      (show ‖A.F y w-A.F u w‖<δ by
        simpa[dist_eq_norm,norm_sub_rev] using hu w hw).trans_le (hδmin w hw)
    have hCount:=TauCeti.rouche hAna (hnu.1.mono hBall) hR
    rw[actual_only_zero_order_sum (mem_ball_self hs)
      (fun w hw=>A.sole w (hBall (ball_subset_closedBall hw))),A.modelOrder] at hCount
    have hEq:(∑ᶠ w∈ball z s,analyticOrderNatAt (A.F u) w)=
      (∑ᶠ w∈(Fiber G u∩ball z s),m u w):=by
      simp_rw [finsum_eq_indicator_apply]
      change (∑ᶠ w:ℂ,(ball z s).indicator (analyticOrderNatAt (A.F u)) w)=
        ∑ᶠ w:ℂ,(Fiber G u∩ball z s).indicator (m u) w
      congr 1
      funext w
      by_cases hb:w∈ball z s
      · have hCl:=hBall (ball_subset_closedBall hb)
        rw[indicator_of_mem hb]
        by_cases hg:w∈Fiber G u
        · rw[indicator_of_mem (show w∈Fiber G u∩ball z s from ⟨hg,hb⟩),hnu.2.2 w hCl hg]
        · rw[indicator_of_notMem (show w∉Fiber G u∩ball z s from fun h=>hg h.1)]
          by_contra hn
          exact hg ((hnu.2.1 w hCl).1 (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn))
      · rw[indicator_of_notMem hb,
          indicator_of_notMem (show w∉Fiber G u∩ball z s from fun h=>hb h.2)]
    exact hEq.symm.trans hCount.symm

theorem actual_compact_residual_degree_constant [PreconnectedSpace Y]
    {G:Set (Y × ℂ)}(hG:IsCompact G){m:Y→ℂ→ℕ}
    (hL:∀y z,z∈Fiber G y→Nonempty (LocalResidual G m y z))(y y₀:Y):
    (∑ᶠ z∈Fiber G y,m y z)=(∑ᶠ z∈Fiber G y₀,m y₀ z):=
  actual_compact_local_degree_constant hG (actual_local_residual_conservation hL) y y₀

end GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
