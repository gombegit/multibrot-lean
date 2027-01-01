/- Extract an actual countable sequence from genuine joint ultrafilter
limits while retaining any cofinal eligibility condition at EVERY time.
Both inverse and forward charts move jointly; no pointwise-only
diagonal selection is substituted. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveJointSelection
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_joint_select_with_eventual_condition {ι E:Type*}
    [PseudoMetricSpace E] {l:Filter ι}[NeBot l]
    {c:ι→E}{c₀:E}(hc:Tendsto c l (𝓝 c₀))
    {J:ι→ℂ≃ₜℂ}{H:ℂ≃ₜℂ}
    (hJ:∀z:ℂ,Tendsto (fun u:ι × ℂ=>J u.1 u.2) (l×ˢ𝓝 z) (𝓝 (H z)))
    (hInv:∀z:ℂ,Tendsto (fun u:ι × ℂ=>(J u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (H.symm z)))
    {P:ι→Prop}(hP:∀ᶠ j in l,P j):
    ∃s:ℕ→ι,(∀n,P (s n))∧Tendsto (c∘s) atTop (𝓝 c₀)∧
      (∀z,Joint (fun n=>⇑(J (s n))) H z)∧
      ∀z,Joint (fun n=>⇑(J (s n)).symm) H.symm z:=by
  have hDraw (F:ι→ℂ→ℂ)(G:ℂ→ℂ)(hG:Continuous G)
      (hF:∀z,Tendsto (fun u:ι × ℂ=>F u.1 u.2) (l×ˢ𝓝 z) (𝓝 (G z)))
      (n:ℕ)(ε:ℝ)(hε:0<ε):
      ∀ᶠ j in l,∀z∈closedBall (0:ℂ) n, dist (F j z) (G z)<ε:=by
    suffices h : ∀ᶠ u : ι × ℂ in l ×ˢ 𝓝ˢ (closedBall (0:ℂ) (n:ℝ)),
        dist (F u.1 u.2) (G u.2) < ε from
      h.curry.mono (fun _ hj => hj.self_of_nhdsSet)
    apply (isCompact_closedBall (0:ℂ) (n:ℝ)).mem_prod_nhdsSet_of_forall
    intro z hz
    have h2:Tendsto (fun u:ι × ℂ=>G u.2) (l×ˢ𝓝 z) (𝓝 (G z)):=
      (hG.tendsto z).comp tendsto_snd
    have h3:= (hF z).dist h2
    exact h3.eventually (Iio_mem_nhds (by simpa using hε))
  have hN(n:ℕ):∃j:ι,P j∧dist (c j) c₀<1/((n:ℝ)+1)∧
    (∀z∈closedBall (0:ℂ) n,dist (J j z) (H z)<1/((n:ℝ)+1))∧
    (∀z∈closedBall (0:ℂ) n,dist ((J j).symm z) (H.symm z)<1/((n:ℝ)+1)):=by
    have hε:0<1/((n:ℝ)+1):=by positivity
    exact (hP.and ((Metric.tendsto_nhds.1 hc _ hε).and
      ((hDraw (fun j=>⇑(J j)) H H.continuous hJ n _ hε).and
      (hDraw (fun j=>⇑(J j).symm) H.symm H.symm.continuous hInv n _ hε)))).exists
  choose s hS hC hF hI using hN
  have hε:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hBound(ε:ℝ)(he:0<ε):∀ᶠ n:ℕ in atTop,1/((n:ℝ)+1)<ε:=
    hε.eventually (Iio_mem_nhds he)
  have hc':Tendsto (c∘s) atTop (𝓝 c₀):=Metric.tendsto_nhds.2 fun ε he=>
    (hBound ε he).mono fun n hn=>(hC n).trans hn
  have hJoint (F:ℕ→ℂ→ℂ)(G:ℂ→ℂ)(hG:Continuous G)
      (hFG:∀(n:ℕ) z,z∈closedBall (0:ℂ) n→dist (F n z) (G z)<1/((n:ℝ)+1)):
      ∀z,Joint F G z:=by
    intro z
    unfold Joint
    refine Metric.tendsto_nhds.2 fun ε he=>?_
    obtain ⟨N,hN⟩:=exists_nat_gt (‖z‖+1)
    have hNear:∀ᶠ w:ℂ in 𝓝 z,w∈ball z 1:=
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hD:∀ᶠ q:ℕ × ℂ in atTop×ˢ𝓝 z,dist (G q.2) (G z)<ε/2:=
      Metric.tendsto_nhds.1 ((hG.tendsto z).comp tendsto_snd) _ (half_pos he)
    have hA:∀ᶠ q:ℕ × ℂ in atTop×ˢ𝓝 z,1/((q.1:ℝ)+1)<ε/2:=
      tendsto_fst.eventually (hBound _ (half_pos he))
    have hB:∀ᶠ q:ℕ × ℂ in atTop×ˢ𝓝 z,N≤q.1:=
      tendsto_fst.eventually (eventually_ge_atTop N)
    have hW:∀ᶠ q:ℕ × ℂ in atTop×ˢ𝓝 z,q.2∈ball z 1:=
      tendsto_snd.eventually hNear
    filter_upwards[hD,hA,hB,hW] with q hd ha hb hw
    have hwB:q.2∈closedBall (0:ℂ) q.1:=by
      rw[mem_closedBall_zero_iff]
      have ht:‖q.2‖≤‖q.2-z‖+‖z‖:=by
        simpa only[sub_add_cancel] using norm_add_le (q.2-z) z
      have hv:‖q.2-z‖<1:=by simpa only[mem_ball,dist_eq_norm] using hw
      exact (show ‖q.2‖ ≤ (N:ℝ) by linarith).trans (by exact_mod_cast hb)
    exact (dist_triangle (F q.1 q.2) (G q.2) (G z)).trans_lt
      (by linarith[(hFG q.1 q.2 hwB).trans ha])
  exact ⟨s,hS,hc',hJoint _ _ H.continuous hF,hJoint _ _ H.symm.continuous hI⟩
end GeneralMultibrot.ActualPrimitiveJointSelection
