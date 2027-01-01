/- Branch-safe whole-copy clamping: improve only the connected lifted
component through the actual root, not every inverse branch above its
physical image. Holomorphic openness and compact clopen separation
supply the entire parameter continuum even through a co-root fold. -/
module
public import GeneralMultibrot.UnboundedOpenChartCopy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedOpenPreimageCopy
set_option maxHeartbeats 2800000

theorem actual_copy_shrink_by_open_preimage {N:Set ℂ}
    (hN:IsCompact N)(hConn:IsPreconnected N){P:ℂ→ℂ}{ξ:ℂ}(ha:P ξ∈N)
    {R ρ σ B:ℝ}(hρ:0<ρ)(hρR:ρ<R)(hσ:0≤σ)(hσρ:σ<ρ)(hB:0≤B)
    (hP:AnalyticOnNhd ℂ P (ball ξ R))
    (hne:¬∃ z:ℂ,∀w∈ball ξ R,P w=z)
    (hDer:∀w∈closedBall ξ ρ,‖deriv P w‖≤B)
    (hImprove:∀w∈connectedComponentIn (closedBall ξ ρ∩P⁻¹' N) ξ,
      w≠ξ→‖w-ξ‖≤σ):
    N⊆P '' closedBall ξ σ∧N⊆closedBall (P ξ) (B*σ)∧
      ∀x∈N,∀y∈N,‖x-y‖≤2*B*σ:=by
  classical
  let K:=closedBall ξ ρ∩P⁻¹' N
  have hPopen:∀ U'⊆ball ξ R,IsOpen U'→IsOpen (P '' U'):=
    (hP.is_constant_or_isOpen (convex_ball ξ R).isPreconnected).resolve_left hne
  have hPC:ContinuousOn P (closedBall ξ ρ):=hP.continuousOn.mono (closedBall_subset_ball hρR)
  have hKc:IsCompact K:=by
    letI:CompactSpace (closedBall ξ ρ):=isCompact_iff_compactSpace.1 (isCompact_closedBall ξ ρ)
    have hc:Continuous (fun x:closedBall ξ ρ=>P (x:ℂ)):=continuousOn_iff_continuous_domRestrict.1 hPC
    have hC:IsClosed {x:closedBall ξ ρ|P (x:ℂ)∈N}:=hN.isClosed.preimage hc
    have hEq:K=Subtype.val '' {x:closedBall ξ ρ|P (x:ℂ)∈N}:=by
      ext w;constructor
      · rintro ⟨hw,hwN⟩;exact ⟨⟨w,hw⟩,hwN,rfl⟩
      · rintro ⟨w,hw,rfl⟩;exact ⟨w.2,hw⟩
    rw [hEq];exact hC.isCompact.image continuous_subtype_val
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hKc
  letI:PreconnectedSpace N:=isPreconnected_iff_preconnectedSpace.1 hConn
  have hξK:ξ∈K:=⟨mem_closedBall_self hρ.le,ha⟩
  let a':K:=⟨ξ,hξK⟩
  have hKPC:Continuous (fun x:K=>P (x:ℂ)):=continuousOn_iff_continuous_domRestrict.1 (hPC.mono inter_subset_left)
  have hCsmall:∀w∈connectedComponentIn K ξ,‖w-ξ‖≤σ:=by
    intro w hw
    by_cases he:w=ξ
    · simp [he,hσ]
    · exact hImprove w hw he
  have hSub:N⊆P '' closedBall ξ σ:=by
    intro z hz
    by_contra hNo
    let Fbad:Set K:={w|‖(w:ℂ)-ξ‖=ρ}∪{w|P (w:ℂ)=z}
    have hBadC:IsCompact Fbad:= ((isClosed_eq ((continuous_subtype_val.sub continuous_const).norm) continuous_const).union
      (isClosed_eq hKPC continuous_const)).isCompact
    have hDis:Disjoint Fbad (⋂ U:{U:Set K//IsClopen U∧a'∈U},(U:Set K)):=by
      rw [←connectedComponent_eq_iInter_isClopen,Set.disjoint_left]
      intro x hx hxC
      have hcx:(x:ℂ)∈connectedComponentIn K ξ:=by rw [connectedComponentIn_eq_image hξK];exact mem_image_of_mem _ hxC
      have hSmall:=hCsmall _ hcx
      rcases hx with hρx|hxz
      · change ‖(x:ℂ)-ξ‖=ρ at hρx
        exact hσρ.not_ge (by simpa [hρx] using hSmall)
      · exact hNo ⟨x,mem_closedBall_iff_norm.2 hSmall,hxz⟩
    obtain ⟨I,hI⟩:=hBadC.elim_finite_subfamily_closed
      (fun U:{U:Set K//IsClopen U∧a'∈U}=>(U:Set K)) (fun U=>U.2.1.isClosed) hDis
    let F:Set K:=⋂ U∈I,(U:Set K)
    have hF:IsClopen F:=isClopen_biInter_finset fun U _=>U.2.1
    have haF:a'∈F:=mem_iInter₂.2 fun U _=>U.2.2
    have hFavoid:∀x∈F,x∉Fbad:=fun x hx hbad=>Set.disjoint_left.1 hI hbad hx
    let G:Set N:={y|∃x∈F,P (x:ℂ)=(y:ℂ)}
    have hGc:IsClosed G:=by
      have hI:IsCompact ((fun x:K=>P (x:ℂ)) '' F):=hF.isClosed.isCompact.image hKPC
      have hG:G=Subtype.val ⁻¹' ((fun x:K=>P (x:ℂ)) '' F):=by ext y;simp [G]
      rw [hG];exact hI.isClosed.preimage continuous_subtype_val
    have hGo:IsOpen G:=by
      obtain ⟨O,hO,hOF⟩:=isOpen_induced_iff.1 hF.isOpen
      have hG:G=Subtype.val ⁻¹' (P '' (O∩ball ξ ρ)):=by
        ext y;constructor
        · rintro ⟨x,hx,hxy⟩
          have hxO:(x:ℂ)∈O:=by rw [←hOF] at hx;exact hx
          have hxρ:‖(x:ℂ)-ξ‖<ρ:=lt_of_le_of_ne (mem_closedBall_iff_norm.1 x.2.1)
            (fun he=>hFavoid x hx (Or.inl he))
          exact ⟨x,⟨hxO,mem_ball_iff_norm.2 hxρ⟩,hxy⟩
        · rintro ⟨w,hw,hwy⟩
          have hwK:w∈K:=⟨ball_subset_closedBall hw.2,by change P w∈N;rw [hwy];exact y.2⟩
          refine ⟨⟨w,hwK⟩,?_,hwy⟩
          rw [←hOF];exact hw.1
      rw [hG]
      exact (hPopen _ (inter_subset_right.trans (ball_subset_ball hρR.le)) (hO.inter isOpen_ball)).preimage continuous_subtype_val
    have hGu:G=univ:=IsClopen.eq_univ ⟨hGc,hGo⟩ ⟨⟨P ξ,ha⟩,a',haF,rfl⟩
    obtain ⟨x,hx,hxz⟩:⟨z,hz⟩∈G:=hGu ▸ mem_univ _
    exact hFavoid x hx (Or.inr hxz)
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

end GeneralMultibrot.UnboundedOpenPreimageCopy
