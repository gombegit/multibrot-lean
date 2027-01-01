/- The ordinary whole-copy bootstrap at an inactive co-root. A true
analytic inverse multiplier chart is open, although it may ramify at
multiplier 1 and consequently fail to be globally injective. Compact
clopen separation in the actual image sublevel is sufficient. -/
module
public import GeneralMultibrot.UnboundedClampedCopy
public import Mathlib.Analysis.Complex.OpenMapping
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedOpenChartCopy
set_option maxHeartbeats 2200000

/-- Whole-copy contraction from a genuine open analytic collar and a
strict improvement on the root component of its image sublevel. No
univalent projected multiplier chart or global multiplier on N. -/
theorem actual_copy_shrink_by_open_chart {N:Set ℂ}
    (hN:IsCompact N)(hConn:IsPreconnected N){P:ℂ→ℂ}{ξ:ℂ}(ha:P ξ∈N)
    {R ρ σ B:ℝ}(hρ:0<ρ)(hρR:ρ<R)(hσ:0≤σ)(hσρ:σ<ρ)(hB:0≤B)
    (hP:AnalyticOnNhd ℂ P (ball ξ R))
    (hne:¬∃ z:ℂ,∀w∈ball ξ R,P w=z)
    (hDer:∀w∈closedBall ξ ρ,‖deriv P w‖≤B)
    (hImprove:∀w∈closedBall ξ ρ,
      P w∈connectedComponentIn (N∩P '' closedBall ξ ρ) (P ξ)→
      w≠ξ→‖w-ξ‖≤σ):
    N⊆P '' closedBall ξ σ∧N⊆closedBall (P ξ) (B*σ)∧
      ∀x∈N,∀y∈N,‖x-y‖≤2*B*σ:=by
  classical
  let K:=N∩P '' closedBall ξ ρ
  let U:=P '' ball ξ ρ
  have hPopen:∀ U'⊆ball ξ R,IsOpen U'→IsOpen (P '' U'):=
    (hP.is_constant_or_isOpen (convex_ball ξ R).isPreconnected).resolve_left hne
  have hUo:IsOpen U:=hPopen _ (ball_subset_ball hρR.le) isOpen_ball
  have hKc:IsCompact K:=hN.inter_right ((isCompact_closedBall ξ ρ).image_of_continuousOn
    (hP.continuousOn.mono (closedBall_subset_ball hρR))).isClosed
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hKc
  have haK:P ξ∈K:=⟨ha,⟨ξ,mem_closedBall_self hρ.le,rfl⟩⟩
  let a':K:=⟨P ξ,haK⟩
  have hCU:connectedComponentIn K (P ξ)⊆U:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:z∈P '' closedBall ξ ρ:=(connectedComponentIn_subset _ _ hz).2
    refine ⟨w,mem_ball_iff_norm.2 ?_,rfl⟩
    by_cases he:w=ξ
    · simpa [he] using hρ
    · exact (hImprove w hw hz he).trans_lt hσρ
  have hOutside:IsCompact {x:K|(x:ℂ)∉U}:=(hUo.isClosed_compl.preimage continuous_subtype_val).isCompact
  obtain ⟨F,hF,haF,hFU⟩:∃ F:Set K,IsClopen F∧a'∈F∧∀x∈F,(x:ℂ)∈U:=by
    have hDis:Disjoint {x:K|(x:ℂ)∉U}
      (⋂ V:{V:Set K//IsClopen V∧a'∈V},(V:Set K)):=by
      rw [←connectedComponent_eq_iInter_isClopen,Set.disjoint_left]
      intro x hx hxC
      apply hx
      apply hCU
      rw [connectedComponentIn_eq_image haK]
      exact mem_image_of_mem _ hxC
    obtain ⟨I,hI⟩:=hOutside.elim_finite_subfamily_closed
      (fun V:{V:Set K//IsClopen V∧a'∈V}=>(V:Set K)) (fun V=>V.2.1.isClosed) hDis
    refine ⟨⋂ V∈I,(V:Set K),isClopen_biInter_finset fun V _=>V.2.1,
      mem_iInter₂.2 fun V _=>V.2.2,?_⟩
    intro x hx
    by_contra hxOut
    exact Set.disjoint_left.1 hI hxOut hx
  let G:Set N:={x|∃ y∈F,(y:ℂ)=(x:ℂ)}
  have hGc:IsClosed G:=by
    have hI:IsCompact (Subtype.val '' F:Set ℂ):=hF.isClosed.isCompact.image continuous_subtype_val
    have hG:G=Subtype.val ⁻¹' (Subtype.val '' F:Set ℂ):=by ext x;simp [G]
    rw [hG];exact hI.isClosed.preimage continuous_subtype_val
  have hGo:IsOpen G:=by
    obtain ⟨O,hO,hOF⟩:=isOpen_induced_iff.1 hF.isOpen
    have hG:G={x:N|(x:ℂ)∈O∧(x:ℂ)∈U}:=by
      ext x;constructor
      · rintro ⟨y,hy,hyx⟩
        have hyo:(y:ℂ)∈O:=by rw [←hOF] at hy;exact hy
        exact ⟨hyx ▸ hyo,hyx ▸ hFU y hy⟩
      · rintro ⟨hxO,hxU⟩
        have hxK:(x:ℂ)∈K:=⟨x.2,image_mono ball_subset_closedBall hxU⟩
        refine ⟨⟨x,hxK⟩,?_,rfl⟩
        rw [←hOF];exact hxO
    rw [hG]
    exact (hO.preimage continuous_subtype_val).inter (hUo.preimage continuous_subtype_val)
  letI:PreconnectedSpace N:=isPreconnected_iff_preconnectedSpace.1 hConn
  have hGu:G=univ:=IsClopen.eq_univ ⟨hGc,hGo⟩ ⟨⟨P ξ,ha⟩,a',haF,rfl⟩
  have hNK:N⊆K:=by
    intro z hz
    obtain ⟨x,hx,he⟩:⟨z,hz⟩∈G:=hGu ▸ mem_univ _
    change (x:ℂ)=z at he
    rw [←he];exact x.2
  have hKN:K=N:=subset_antisymm inter_subset_left hNK
  have hC:connectedComponentIn K (P ξ)=N:=by rw [hKN];exact hConn.connectedComponentIn ha
  have hSub:N⊆P '' closedBall ξ σ:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:z∈P '' closedBall ξ ρ:=(hNK hz).2
    refine ⟨w,mem_closedBall_iff_norm.2 ?_,rfl⟩
    by_cases he:w=ξ
    · simpa [he] using hσ
    · exact hImprove w hw (hC.symm ▸ hz) he
  have hBound:N⊆closedBall (P ξ) (B*σ):=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hSub hz
    have hwρ:w∈closedBall ξ ρ:=closedBall_subset_closedBall hσρ.le hw
    apply mem_closedBall_iff_norm.2
    have h:‖P w-P ξ‖≤B*‖w-ξ‖:=(convex_closedBall ξ ρ).norm_image_sub_le_of_norm_deriv_le
      (fun w hw=>(hP w (closedBall_subset_ball hρR hw)).differentiableAt) hDer (mem_closedBall_self hρ.le) hwρ
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hw) hB)
  refine ⟨hSub,hBound,?_⟩
  intro x hx y hy
  have h:=norm_sub_le (x-P ξ) (y-P ξ)
  rw [sub_sub_sub_cancel_right] at h
  linarith [mem_closedBall_iff_norm.1 (hBound hx),mem_closedBall_iff_norm.1 (hBound hy)]

end GeneralMultibrot.UnboundedOpenChartCopy
