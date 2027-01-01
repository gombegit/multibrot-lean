/-
Private general-degree Multibrot.
Non-LC ordinary exterior image of a genuine attached compact full fan.
The specified single circular attachment is proved from the marked
zero-angle side, not assumed from any boundary extension of the entire
continuum chart. The image with that one filled point is compact, full,
and homeomorphic to the physical fan.
-/
module
public import GeneralMultibrot.CanonicalFanNeighborhood
public import GeneralMultibrot.CanonicalCircularSideLabel
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Basic

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)

/-- The union of two physical full compacta meeting at one point is full.
Use actual planar Janiszewski, not an intersection-of-components axiom. -/
lemma attached_union_full {K G : Set ℂ} (hK : IsCompact K)
    (hG : IsCompact G) (hKf : IsPreconnected Kᶜ)
    (hGf : IsPreconnected Gᶜ) {p : ℂ} (ha : K∩G={p}) :
    IsPreconnected (K∪G)ᶜ := by
  rcases ((K∪G)ᶜ).eq_empty_or_nonempty with h|⟨a,ha'⟩
  · rw [h]; exact isPreconnected_empty
  have he : connectedComponentIn (K∪G)ᶜ a=(K∪G)ᶜ := by
    apply Subset.antisymm (connectedComponentIn_subset _ _)
    intro b hb
    have hST : IsPreconnected (K∩G) := by rw [ha]; exact isPreconnected_singleton
    apply TauCeti.janiszewski hK.isClosed hG.isClosed hK.isBounded hG.isBounded hST
    · rw [hKf.connectedComponentIn (show a∈Kᶜ from fun e=>ha' (Or.inl e))]
      exact fun e=>hb (Or.inl e)
    · rw [hGf.connectedComponentIn (show a∈Gᶜ from fun e=>ha' (Or.inr e))]
      exact fun e=>hb (Or.inr e)
  rw [←he]; exact isPreconnected_connectedComponentIn

/-- A marked physical fan attached to K at exactly p, whose actual
ordinary chart lies on the side with sole circular closure q, has a
genuine compact one-point-filled exterior image. The extension is only
on this fan; the boundary of K need not be locally connected. -/
theorem actual_attached_fan {K G : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    (hK : IsCompact K) (hG : IsCompact G) (hGc : IsPreconnected G)
    (hGn : G.Nontrivial) (hfull : IsPreconnected (K∪G)ᶜ) {p q : ℂ}
    (ha : K∩G={p}) (hq : ‖q‖=1) {U : Set ℂ}
    (hU : θ '' (G\{p})⊆U) (hside : ∀ w∈closure U,‖w‖=1→w=q) :
    let F := insert q (θ '' (G\{p}))
    IsCompact F ∧ IsPreconnected F ∧ IsPreconnected Fᶜ ∧ F.Nontrivial ∧
      F∩closedBall (0:ℂ) 1={q} ∧
      ∃ ψ : ℂ→ℂ, ContinuousOn ψ G ∧ InjOn ψ G ∧ ψ '' G=F ∧ ψ p=q ∧
        ∀ z∈G\{p}, ψ z=θ z := by
  classical
  let I := θ '' (G\{p})
  let F := insert q I
  change IsCompact F ∧ IsPreconnected F ∧ IsPreconnected Fᶜ ∧ F.Nontrivial ∧
      F∩closedBall (0:ℂ) 1={q} ∧
      ∃ ψ : ℂ→ℂ, ContinuousOn ψ G ∧ InjOn ψ G ∧ ψ '' G=F ∧ ψ p=q ∧
        ∀ z∈G\{p}, ψ z=θ z
  have hpKG : p∈K∩G := by rw [ha]; exact mem_singleton p
  have hGout : G\{p}⊆Kᶜ := fun z hz hk=>hz.2 (ha ▸ (show z∈K∩G from ⟨hk,hz.1⟩))
  have hIout : I⊆exterior := by
    rintro w ⟨z,hz,rfl⟩
    exact E.theta_maps (hGout hz)
  have hFball : F∩closedBall (0:ℂ) 1={q} := by
    ext w; constructor
    · intro hw
      rcases hw.1 with he|hi
      · exact he
      · exact False.elim (not_le_of_gt (hIout hi) (mem_closedBall_zero_iff.mp hw.2))
    · rintro rfl
      exact ⟨Or.inl rfl,mem_closedBall_zero_iff.mpr hq.le⟩
  have hFnR : ∃ z∈G, z≠p := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hGn
    by_cases hx' : x=p
    · exact ⟨y,hy,fun hy'=>hxy (hx'.trans hy'.symm)⟩
    · exact ⟨x,hx,hx'⟩
  have hIcl : closure I⊆F := by
    intro w hw
    have hn : 1≤‖w‖ := closure_minimal (fun t ht=>(hIout ht).le)
      (isClosed_le continuous_const continuous_norm) hw
    rcases hn.eq_or_lt with he|hlt
    · have e : w=q := hside w (closure_mono hU hw) he.symm
      exact Or.inl e
    · obtain ⟨seq,hseq,hlim⟩ := mem_closure_iff_seq_limit.mp hw
      have hEx : w∈exterior := hlt
      have hcv : ContinuousAt φ w := E.phi_diff.continuousOn.continuousAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hEx)
      have hwG : φ w∈G := hG.isClosed.mem_of_tendsto (hcv.tendsto.comp hlim)
        (Eventually.of_forall fun n=>by
          obtain ⟨z,hz,he⟩ := hseq n
          change φ (seq n)∈G
          rw [←he,E.right _ (hGout hz)]; exact hz.1)
      have hwGp : φ w∈G\{p} := ⟨hwG,fun h=>by
        have e : φ w=p := h
        exact E.phi_maps hEx (e.symm ▸ hpKG.1)⟩
      exact Or.inr ⟨φ w,hwGp,E.left _ hEx⟩
  have hFclosed : IsClosed F := by
    rw [← closure_eq_iff_isClosed]
    apply Subset.antisymm _ subset_closure
    change closure ({q}∪I)⊆F
    rw [closure_union,isClosed_singleton.closure_eq]
    exact union_subset (fun _ h=>Or.inl h) hIcl
  obtain ⟨R,hR⟩ := hG.isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := E.theta_bdd (R+1)
  have hFb : IsBounded F := isBounded_singleton.union
    (isBounded_closedBall.subset fun w hw=>by
      obtain ⟨z,hz,rfl⟩ := hw
      exact mem_closedBall_zero_iff.mpr (hB z (hGout hz) (by linarith [hR z hz.1])))
  have hFc : IsCompact F := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hFclosed,hFb⟩
  let ψ : ℂ→ℂ := fun z=>if z=p then q else θ z
  have hψp : ψ p=q := if_pos rfl
  have hψout : ∀ z∈G\{p},ψ z=θ z := fun z hz=>if_neg hz.2
  have hψimage : ψ '' G=F := by
    ext w; constructor
    · rintro ⟨z,hz,rfl⟩
      by_cases e : z=p
      · subst z; exact Or.inl hψp
      · rw [hψout _ ⟨hz,e⟩]; exact Or.inr ⟨z,⟨hz,e⟩,rfl⟩
    · intro hw
      rcases hw with he|hi
      · exact ⟨p,hpKG.2,hψp.trans he.symm⟩
      · obtain ⟨z,hz,he⟩ := hi
        exact ⟨z,hz.1,(hψout _ hz).trans he⟩
  have hψc : ContinuousOn ψ G := by
    intro z hz
    by_cases e : z=p
    · subst z
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let S : Set ℂ := F\ball q ε
      have hSc : IsCompact S := hFc.inter_right isOpen_ball.isClosed_compl
      have hSo : S⊆exterior := by
        intro w hw
        change 1<‖w‖
        by_contra! he
        have he' : w∈{q} := hFball ▸ (show w∈F∩closedBall (0:ℂ) 1 from
          ⟨hw.1,mem_closedBall_zero_iff.mpr he⟩)
        have ew : w=q := he'
        subst w
        exact hw.2 (mem_ball_self hε)
      have hP : IsCompact (φ '' S) := hSc.image_of_continuousOn (E.phi_diff.continuousOn.mono hSo)
      have hpP : p∉φ '' S := by
        rintro ⟨w,hw,he⟩
        exact E.phi_maps (hSo hw) (he.symm ▸ hpKG.1)
      obtain ⟨δ,hδ,hδP⟩ := Metric.isOpen_iff.mp hP.isClosed.isOpen_compl p hpP
      refine ⟨δ,hδ,fun x hx hxp=>?_⟩
      rw [hψp]
      by_cases ex : x=p
      · subst x; rw [hψp,dist_self]; exact hε
      · rw [hψout _ ⟨hx,ex⟩]
        by_contra! hn
        have hwS : θ x∈S := ⟨Or.inr ⟨x,⟨hx,ex⟩,rfl⟩,fun he=>not_lt_of_ge hn (mem_ball.mp he)⟩
        exact hδP (mem_ball.mpr hxp) ⟨θ x,hwS,E.right _ (hGout ⟨hx,ex⟩)⟩
    · have hzo : z∈Kᶜ := hGout ⟨hz,e⟩
      have hc : ContinuousAt θ z := E.theta_diff.continuousOn.continuousAt
        (hK.isClosed.isOpen_compl.mem_nhds hzo)
      have he : ψ=ᶠ[𝓝 z] θ := by
        filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show z∈({p}:Set ℂ)ᶜ from e)] with w hw
        exact if_neg hw
      exact (hc.congr_of_eventuallyEq he).continuousWithinAt
  have hψinj : InjOn ψ G := by
    intro x hx y hy e
    by_cases hxp : x=p
    · subst x
      by_contra h
      have he := E.theta_maps (hGout ⟨hy,Ne.symm h⟩)
      rw [hψp,hψout _ ⟨hy,Ne.symm h⟩] at e
      change 1<‖θ y‖ at he
      rw [←e,hq] at he
      exact (lt_irrefl _) he
    · by_cases hyp : y=p
      · subst y
        have he := E.theta_maps (hGout ⟨hx,hxp⟩)
        rw [hψp,hψout _ ⟨hx,hxp⟩] at e
        change 1<‖θ x‖ at he
        rw [e,hq] at he
        exact False.elim ((lt_irrefl _) he)
      · rw [hψout _ ⟨hx,hxp⟩,hψout _ ⟨hy,hyp⟩] at e
        rw [←E.right _ (hGout ⟨hx,hxp⟩),e,E.right _ (hGout ⟨hy,hyp⟩)]
  have hFcon : IsPreconnected F := by rw [←hψimage]; exact hGc.image _ hψc
  have hFn : F.Nontrivial := by
    obtain ⟨x,hx,hxp⟩ := hFnR
    refine ⟨q,Or.inl rfl,θ x,Or.inr ⟨x,⟨hx,hxp⟩,rfl⟩,?_⟩
    have he := E.theta_maps (hGout ⟨hx,hxp⟩)
    change 1<‖θ x‖ at he
    exact fun e=>not_lt_of_ge hq.le (by simpa [←e] using he)
  let A : Set ℂ := closedBall (0:ℂ) 1\{q}
  let B' : Set ℂ := exterior\F
  have hB'e : B'=θ '' (K∪G)ᶜ := by
    ext w; constructor
    · intro hw
      have hφ : φ w∈Kᶜ := E.phi_maps hw.1
      have hφG : φ w∉G := by
        intro h
        have hn : φ w≠p := fun e=>hφ (e.symm ▸ hpKG.1)
        exact hw.2 (Or.inr ⟨φ w,⟨h,hn⟩,E.left _ hw.1⟩)
      exact ⟨φ w,fun h=>h.elim hφ hφG,E.left _ hw.1⟩
    · rintro ⟨z,hz,rfl⟩
      have hzK : z∈Kᶜ := fun e=>hz (Or.inl e)
      have he := E.theta_maps hzK
      refine ⟨he,fun h=>?_⟩
      rcases h with h|h
      · have heq : θ z=q := h
        change 1<‖θ z‖ at he
        rw [heq,hq] at he; exact (lt_irrefl _) he
      · obtain ⟨x,hx,hx'⟩ := h
        have ex := congrArg φ hx'; rw [E.right _ (hGout hx),E.right _ hzK] at ex
        exact hz (Or.inr (ex ▸ hx.1))
  have hB' : IsPreconnected B' := by
    rw [hB'e]
    exact hfull.image _ (E.theta_diff.continuousOn.mono fun z hz h=>hz (Or.inl h))
  have hA : IsPreconnected A := (convex_ball (0:ℂ) 1).isPreconnected.subset_closure
    (fun z hz=>⟨ball_subset_closedBall hz,fun e=>by
      have ee : z=q := e
      have hn := mem_ball_zero_iff.mp hz
      rw [ee,hq] at hn
      exact (lt_irrefl _) hn⟩)
    (by rw [closure_ball _ one_ne_zero]; exact sdiff_subset)
  let r := -q
  have hrN : ‖r‖=1 := by simp [r,hq]
  have hrq : r≠q := by
    intro e
    have e' : q=0 := by dsimp [r] at e; linear_combination -(1/2:ℂ)*e
    simp [e'] at hq
  have hrF : r∉F := fun h=>by
    have ee : r∈F∩closedBall (0:ℂ) 1 := ⟨h,mem_closedBall_zero_iff.mpr hrN.le⟩
    rw [hFball] at ee
    exact hrq ee
  obtain ⟨δ,hδ,hδF⟩ := Metric.isOpen_iff.mp hFclosed.isOpen_compl r hrF
  have hrB : r∈closure B' := circle_point_closure_cap hrN hδ (fun z hz=>
    ⟨lt_of_not_ge (fun e=>hz.2 (mem_closedBall_zero_iff.mpr e)),hδF hz.1⟩)
  have hB'r : IsPreconnected (insert r B') := hB'.subset_closure
    (subset_insert _ _) (fun z hz=>hz.elim (fun e=>e.symm ▸ hrB) (fun h=>subset_closure h))
  have hrA : r∈A := ⟨mem_closedBall_zero_iff.mpr hrN.le,hrq⟩
  have hFcomp : Fᶜ=A∪insert r B' := by
    ext w; constructor
    · intro hw
      by_cases wn : ‖w‖≤1
      · exact Or.inl ⟨mem_closedBall_zero_iff.mpr wn,fun e=>hw (Or.inl e)⟩
      · exact Or.inr (Or.inr ⟨lt_of_not_ge wn,hw⟩)
    · intro hw
      rcases hw with h|h|h
      · intro hx
        have ee : w∈F∩closedBall (0:ℂ) 1 := ⟨hx,h.1⟩
        rw [hFball] at ee
        exact h.2 ee
      · exact fun hx=>hrF (h ▸ hx)
      · exact h.2
  have hFfull : IsPreconnected Fᶜ := by
    rw [hFcomp]; exact IsPreconnected.union r hrA (Or.inl rfl) hA hB'r
  exact ⟨hFc,hFcon,hFfull,hFn,hFball,ψ,hψc,hψinj,hψimage,hψp,hψout⟩

end GeneralMultibrot.CanonicalFullContinuum
