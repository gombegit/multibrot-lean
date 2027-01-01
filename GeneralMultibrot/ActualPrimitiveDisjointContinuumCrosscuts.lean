/- Two disjoint connected compact little continua with actual arms to
the boundary of ONE disk cannot alternate. The interior need not be
path connected: the proper paths are constructed in the open avoiding
domain, then the first is simplified within its own path image. -/
module
public import GeneralMultibrot.ActualALFiniteRankSimplePath
public import GeneralMultibrot.ActualStarDiskCrossing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualStarDiskCrossing
open GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualPrimitiveDisjointContinuumCrosscuts
set_option maxHeartbeats 2300000

theorem actual_proper_disk_crosscut_in_avoiding_domain
    {a b x y:ℂ}(hab:a≠b){K F:Set ℂ}(hF:IsClosed F)
    (hK:IsPreconnected K)(hx:x∈K)(hy:y∈K)(hKB:K⊆ball (0:ℂ) 1\F)
    (A:Path a x)(B:Path b y)
    (hA:range A⊆(ball (0:ℂ) 1∪{a})\F)
    (hB:range B⊆(ball (0:ℂ) 1∪{b})\F):
    ∃γ:Path a b,Injective γ∧range γ⊆Fᶜ∧
      ∀t∈Ioo (0:I) 1,γ t∈ball (0:ℂ) 1:=by
  let U:=ball (0:ℂ) 1\F
  have hU:IsOpen U:=isOpen_ball.sdiff hF
  have hX:x∈U:=hKB hx
  let W:=connectedComponentIn U x
  have hW:IsOpen W:=hU.connectedComponentIn
  have hxW:x∈W:=mem_connectedComponentIn hX
  have hyW:y∈W:=hK.subset_connectedComponentIn hx hKB hy
  have hWC:IsConnected W:=⟨⟨x,hxW⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨P,hP⟩:=(hW.isConnected_iff_isPathConnected.mp hWC).joinedIn x hxW y hyW
  let γ₀:=A.trans (P.trans B.symm)
  have hRange:range γ₀⊆(ball (0:ℂ) 1∪{a,b})\F:=by
    rw[show γ₀=A.trans (P.trans B.symm) from rfl,Path.trans_range,Path.trans_range,Path.symm_range]
    apply union_subset
    · intro z hz
      rcases hA hz with ⟨h,hF'⟩
      refine ⟨?_,hF'⟩
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (mem_singleton_iff.1 h))
    · apply union_subset
      · intro z hz
        obtain ⟨t,rfl⟩:=hz
        exact ⟨Or.inl ((connectedComponentIn_subset _ _ (hP t)).1),
          (connectedComponentIn_subset _ _ (hP t)).2⟩
      · intro z hz
        rcases hB hz with ⟨h,hF'⟩
        refine ⟨?_,hF'⟩
        rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  obtain ⟨γ,hγ,hsub⟩:=actual_AL_arc_of_completed_path γ₀ hab
  have hγS:=hsub.trans hRange
  refine ⟨γ,hγ,fun z hz=>(hγS hz).2,?_⟩
  intro t ht
  rcases (hγS (mem_range_self t)).1 with h|h
  · exact h
  · rcases h with e|e
    · exact False.elim (ht.1.ne' (hγ (e.trans γ.source.symm)))
    · have e':γ t=b:=mem_singleton_iff.mp e
      exact False.elim (ht.2.ne (hγ (e'.trans γ.target.symm)))

theorem actual_disjoint_continua_no_alternating_arms
    {a b c d:ℝ}(hab:a<b)(hbc:b<c)(hcd:c<d)(hd1:d<a+1)
    {x₀ x₁ y₀ y₁:ℂ}{K L:Set ℂ}
    (hK:IsPreconnected K)(hL:IsPreconnected L)(hLc:IsCompact L)
    (hx₀:x₀∈K)(hx₁:x₁∈K)(hy₀:y₀∈L)(hy₁:y₁∈L)
    (hKB:K⊆ball (0:ℂ) 1)(hLB:L⊆ball (0:ℂ) 1)
    (A:Path (phaseAngle a) x₀)(C:Path (phaseAngle c) x₁)
    (B:Path (phaseAngle b) y₀)(D:Path (phaseAngle d) y₁)
    (hA:range A⊆ball (0:ℂ) 1∪{phaseAngle a})
    (hC:range C⊆ball (0:ℂ) 1∪{phaseAngle c})
    (hB:range B⊆ball (0:ℂ) 1∪{phaseAngle b})
    (hD:range D⊆ball (0:ℂ) 1∪{phaseAngle d})
    (hDis:Disjoint (K∪range A∪range C) (L∪range B∪range D)):False:=by
  let F:=L∪range B∪range D
  have hF:IsClosed F:=((hLc.union (isCompact_range B.continuous)).union
    (isCompact_range D.continuous)).isClosed
  have hKdis:K⊆Fᶜ:=fun z hz hzF=>disjoint_left.1 hDis (Or.inl (Or.inl hz)) hzF
  have hAdis:range A⊆Fᶜ:=fun z hz hzF=>disjoint_left.1 hDis (Or.inl (Or.inr hz)) hzF
  have hCdis:range C⊆Fᶜ:=fun z hz hzF=>disjoint_left.1 hDis (Or.inr hz) hzF
  have hac:phaseAngle a≠phaseAngle c:=by
    intro he
    obtain ⟨k,hk⟩:=GeneralMultibrot.ActualCoLandingPeriod.phaseAngle_eq_iff.1 he
    have hk0:(-1:ℝ)<k:=by linarith
    have hk1:(k:ℝ)<0:=by linarith
    have h₀:(-1:ℤ)<k:=by exact_mod_cast hk0
    have h₁:k<0:=by exact_mod_cast hk1
    omega
  obtain ⟨γ,hγ,hγF,hγB⟩:=actual_proper_disk_crosscut_in_avoiding_domain hac hF
    hK hx₀ hx₁ (fun z hz=>⟨hKB hz,hKdis hz⟩) A C
    (fun z hz=>⟨hA hz,hAdis hz⟩) (fun z hz=>⟨hC hz,hCdis hz⟩)
  have hLdis:L⊆(range γ)ᶜ:=fun z hz hzG=>hγF hzG (Or.inl (Or.inl hz))
  have hBdis:range B⊆(range γ)ᶜ:=fun z hz hzG=>hγF hzG (Or.inl (Or.inr hz))
  have hDdis:range D⊆(range γ)ᶜ:=fun z hz hzG=>hγF hzG (Or.inr hz)
  have hbd:phaseAngle b≠phaseAngle d:=by
    intro he
    obtain ⟨k,hk⟩:=GeneralMultibrot.ActualCoLandingPeriod.phaseAngle_eq_iff.1 he
    have hk0:(-1:ℝ)<k:=by linarith
    have hk1:(k:ℝ)<0:=by linarith
    have h₀:(-1:ℤ)<k:=by exact_mod_cast hk0
    have h₁:k<0:=by exact_mod_cast hk1
    omega
  obtain ⟨η,hη,hηG,hηB⟩:=actual_proper_disk_crosscut_in_avoiding_domain hbd (isCompact_range γ.continuous).isClosed
    hL hy₀ hy₁ (fun z hz=>⟨hLB hz,hLdis hz⟩) B D
    (fun z hz=>⟨hB hz,hBdis hz⟩) (fun z hz=>⟨hD hz,hDdis hz⟩)
  obtain ⟨s,hs,t,ht,he⟩:=actual_disk_alternating_crosscut_intersection hab hbc hcd hd1 γ η hγ hγB hηB
  exact hηG (mem_range_self t) ⟨s,he⟩

end GeneralMultibrot.ActualPrimitiveDisjointContinuumCrosscuts
