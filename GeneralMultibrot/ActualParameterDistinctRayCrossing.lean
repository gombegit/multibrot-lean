/-
Degree-neutral physical counterpart of pinned Kurik MLC/WakeDB.lean
(across), Apache-2.0. Reconstructed with actual degree-d normalized
parameter chart, verified Janiszewski and preconnected-component tools.
-/
module

public import GeneralMultibrot.ActualParameterRaySectors

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
open GeneralMultibrot.PrimitiveExteriorSeparation GeneralMultibrot.PlanarTopologyFacts

namespace GeneralMultibrot.ActualParameterDistinctRayCrossing

set_option maxHeartbeats 1500000

/-- Any complementary component of a pair of genuine parameter rays
which land at distinct parameters reaches the open exterior angular
side (B,A+1). No local connectedness of M_d is assumed. -/
theorem actual_distinct_parameter_rays_across {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B : ℝ} {q p c : ℂ} (hAB : A<B) (hB1 : B<A+1) (hne : q≠p)
    (hA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 p))
    (hc : c∉actualClosedParameterRay E A q∪actualClosedParameterRay E B p) :
    ∃ θ∈Ioo B (A+1),∃ t>0,parameterStrip E (t,θ)∈
      connectedComponentIn (actualClosedParameterRay E A q∪actualClosedParameterRay E B p)ᶜ c := by
  let G := actualClosedParameterRay E A q∪actualClosedParameterRay E B p
  let T := max (scaledPotential d c) 0+1
  have hT : 0<T := by dsimp [T]; linarith [le_max_right (scaledPotential d c) (0:ℝ)]
  have hcT : scaledPotential d c<T := by dsimp [T]; linarith [le_max_left (scaledPotential d c) (0:ℝ)]
  let P := completedParameterRay E A q '' Icc 0 T
  let P' := completedParameterRay E B p '' Icc 0 T
  let Q := (fun θ=>parameterStrip E (T,θ)) '' Icc A B
  let W := P∪Q∪P'
  let Z := W∪{z | T≤scaledPotential d z}
  have hAc := completedParameterRay_continuous E hA
  have hBc := completedParameterRay_continuous E hB
  have hAg := completedParameterRay_potential hd E hA
  have hBg := completedParameterRay_potential hd E hB
  have hQc : Continuous (fun θ=>parameterStrip E (T,θ)) :=
    (continuousOn_parameterStrip E).comp_continuous (continuous_const.prodMk continuous_id) (fun _=>hT)
  have hAi : InjOn (completedParameterRay E A q) (Icc 0 T) := by
    intro u hu v hv he
    have h := congrArg (scaledPotential d) he
    rwa [hAg u hu.1,hAg v hv.1] at h
  have hBi : InjOn (completedParameterRay E B p) (Icc 0 T) := by
    intro u hu v hv he
    have h := congrArg (scaledPotential d) he
    rwa [hBg u hu.1,hBg v hv.1] at h
  have hQi : InjOn (fun θ=>parameterStrip E (T,θ)) (Icc A B) := by
    intro u hu v hv he
    obtain ⟨_,j,hj⟩ := (parameterStrip_fibers E hT hT).1 he
    rcases lt_trichotomy u v with h|h|h
    · exact (no_integer_turn h (by linarith [hu.1,hv.2]) j hj).elim
    · exact h
    · exact (no_integer_turn h (by linarith [hv.1,hu.2]) (-j) (by push_cast; linarith)).elim
  have hPc : IsCompact P := isCompact_Icc.image hAc
  have hP'c : IsCompact P' := isCompact_Icc.image hBc
  have hQcpt : IsCompact Q := isCompact_Icc.image hQc
  have hPf : IsPreconnected Pᶜ := simple_arc_full _ _ _ hT.le hAc.continuousOn hAi
  have hP'f : IsPreconnected P'ᶜ := simple_arc_full _ _ _ hT.le hBc.continuousOn hBi
  have hQf : IsPreconnected Qᶜ := simple_arc_full _ _ _ hAB.le hQc.continuousOn hQi
  have hPQ : P∩Q⊆{parameterStrip E (T,A)} := by
    rintro _ ⟨⟨u,hu,rfl⟩,⟨θ,hθ,he⟩⟩
    have h := congrArg (scaledPotential d) he
    rw [parameterStrip_potential E hT,hAg u hu.1] at h
    subst u
    simp [completedParameterRay,extendLanding,hT]
  have hPP' : Disjoint P P' := by
    apply Set.disjoint_left.2
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    have hh := congrArg (scaledPotential d) he
    rw [hBg v hv.1,hAg u hu.1] at hh
    subst v
    rcases hu.1.eq_or_lt with h|h
    · subst u
      exact hne (by simpa [completedParameterRay,extendLanding] using he.symm)
    · rw [completedParameterRay,extendLanding,ite_eq_left h,
        completedParameterRay,extendLanding,ite_eq_left h] at he
      obtain ⟨_,j,hj⟩ := (parameterStrip_fibers E h h).1 he
      exact no_integer_turn hAB hB1 (-j) (by push_cast; linarith)
  have hPQ_P' : (P∪Q)∩P'⊆{parameterStrip E (T,B)} := by
    rintro z ⟨hz|hz,hz'⟩
    · exact (Set.disjoint_left.1 hPP' hz hz').elim
    · obtain ⟨θ,hθ,rfl⟩ := hz
      obtain ⟨u,hu,he⟩ := hz'
      have h := congrArg (scaledPotential d) he
      rw [hBg u hu.1,parameterStrip_potential E hT] at h
      subst u
      simpa [completedParameterRay,extendLanding,hT] using he.symm
  have hFull : IsPreconnected Wᶜ :=
    full_union_single_point janiszewski_first (hPc.union hQcpt) hP'c
      (full_union_single_point janiszewski_first hPc hQcpt hPf hQf hPQ) hP'f hPQ_P'
  have hZ : IsClosed Z := ((hPc.union hQcpt).union hP'c).isClosed.union
    (isClosed_le continuous_const (continuous_scaledPotential hd))
  have hPsub : P⊆actualClosedParameterRay E A q := by
    rintro _ ⟨u,hu,rfl⟩; exact ⟨u,hu.1,rfl⟩
  have hP'sub : P'⊆actualClosedParameterRay E B p := by
    rintro _ ⟨u,hu,rfl⟩; exact ⟨u,hu.1,rfl⟩
  have hGsub : G⊆Z := by
    rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · by_cases huT : u≤T
      · exact Or.inl (Or.inl (Or.inl ⟨u,⟨hu,huT⟩,rfl⟩))
      · exact Or.inr (by change T≤scaledPotential d (completedParameterRay E A q u); rw [hAg u hu]; exact le_of_not_ge huT)
    · by_cases huT : u≤T
      · exact Or.inl (Or.inr ⟨u,⟨hu,huT⟩,rfl⟩)
      · exact Or.inr (by change T≤scaledPotential d (completedParameterRay E B p u); rw [hBg u hu]; exact le_of_not_ge huT)
  have hcW : c∉W := by
    rintro ((h|h)|h)
    · exact hc (Or.inl (hPsub h))
    · obtain ⟨θ,_,he⟩ := h
      have hh := congrArg (scaledPotential d) he
      rw [parameterStrip_potential E hT] at hh
      exact (ne_of_lt hcT) hh.symm
    · exact hc (Or.inr (hP'sub h))
  have hcZ : c∉Z := by
    rintro (h|h)
    · exact hcW h
    · exact (not_le_of_gt hcT) h
  let S := connectedComponentIn Zᶜ c
  have hSZ : S⊆Zᶜ := connectedComponentIn_subset _ _
  have hSG : S⊆connectedComponentIn Gᶜ c := connectedComponentIn_mono c (compl_subset_compl.2 hGsub)
  by_contra! hno
  have hspread : Wᶜ⊆S := by
    apply component_spreads hZ.isOpen_compl hFull ⟨c,hcW,mem_connectedComponentIn hcZ⟩
    intro w hw hwZ hcl
    have hwT : T≤scaledPotential d w := (not_not.1 hwZ).resolve_left hw
    have hlow : S⊆{z | scaledPotential d z≤T} := by
      intro z hz
      change scaledPotential d z≤T
      exact le_of_not_ge (fun h=>hSZ hz (Or.inr h))
    have heq : scaledPotential d w=T :=
      le_antisymm (closure_minimal hlow (isClosed_le (continuous_scaledPotential hd) continuous_const) hcl) hwT
    obtain ⟨v,hv,hvt,hvw⟩ := parameterStrip_onto hd E (by rwa [heq])
    rw [heq] at hvt
    obtain ⟨j,hj,hj'⟩ := GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip.shifted_fundamental A v.2
    let θ := v.2-(j:ℝ)
    have hθA : A≤θ := by dsimp [θ]; linarith
    have hθ1 : θ<A+1 := by dsimp [θ]; push_cast at hj'; linarith
    have hwθ : parameterStrip E (T,θ)=w := by
      have h := parameterStrip_turn E T θ j
      rw [show θ+(j:ℝ)=v.2 by dsimp [θ]; ring] at h
      rw [←hvt] at h
      rw [←hvt]
      exact h.symm.trans (by convert hvw using 1)
    have hθB : B<θ := by
      by_contra! hb
      exact hw (Or.inl (Or.inr ⟨θ,⟨hθA,hb⟩,hwθ⟩))
    let O := parameterStrip E '' (Ioi 0 ×ˢ Ioo B (A+1))
    have hO : IsOpen O := parameterStrip_open_image hd E (isOpen_Ioi.prod isOpen_Ioo) (fun _ hz=>hz.1)
    have hwO : w∈O := ⟨(T,θ),⟨hT,⟨hθB,hθ1⟩⟩,hwθ⟩
    obtain ⟨_,⟨⟨u,φ⟩,⟨hu,hφ⟩,rfl⟩,hS⟩ := mem_closure_iff_nhds.1 hcl O (hO.mem_nhds hwO)
    exact hno φ hφ u hu (hSG hS)
  let β := (B+(A+1))/2
  have hβ : β∈Ioo B (A+1) := ⟨by dsimp [β]; linarith,by dsimp [β]; linarith⟩
  have ht : 0<T/2 := half_pos hT
  apply hno β hβ (T/2) ht
  apply hSG (hspread ?_)
  rintro ((h|h)|h)
  · obtain ⟨j,hj⟩ := (mem_completed_parameterRay_iff_angle hd E ht hA).1 (hPsub h)
    exact no_integer_turn (hAB.trans hβ.1) hβ.2 j hj
  · obtain ⟨θ,hθ,he⟩ := h
    have hh := congrArg (scaledPotential d) he
    rw [parameterStrip_potential E hT,parameterStrip_potential E ht] at hh
    linarith
  · obtain ⟨j,hj⟩ := (mem_completed_parameterRay_iff_angle hd E ht hB).1 (hP'sub h)
    exact no_integer_turn hβ.1 (by linarith [hβ.2,hAB]) j hj

end GeneralMultibrot.ActualParameterDistinctRayCrossing
