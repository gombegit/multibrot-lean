/-
Private general-degree Multibrot.
Actual fan-junction removal domain, in physical coordinates. A marked
vertical arc may meet the old continuum elsewhere; precisely its
ordinary end-chart trace must not approach the fan's circular mark.
No boundary extension at any other point of the old continuum is used.
-/
module
public import GeneralMultibrot.CanonicalActualFan
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)

theorem physical_fan_avoiding_domain_with_cap {K G H W : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hG : IsCompact G)
    (hGc : IsPreconnected G) (hGn : G.Nontrivial)
    (hfull : IsPreconnected (K∪G)ᶜ) {p q : ℂ} (ha : K∩G={p})
    (hq : ‖q‖=1) {U : Set ℂ} (hU : θ '' (G\{p})⊆U)
    (hside : ∀ w∈closure U,‖w‖=1→w=q)
    (hW : IsOpen W) (hKW : K⊆W) (hGW : G⊆W)
    (hH : IsClosed H) (hGH : Disjoint G H)
    (hqH : q∉closure (θ '' (H\K))) :
    ∃ D : Set ℂ, IsOpen D ∧ IsSimplyConnected D ∧ G\{p}⊆D ∧
      D⊆(W\K)\H ∧
      ∃ δ>0, φ '' (ball q δ\closedBall (0:ℂ) 1)⊆D := by
  obtain ⟨hF,hFc,hFf,hFn,hFball,_,_,_,_,_,_⟩ :=
    actual_attached_fan E hK hG hGc hGn hfull ha hq hU hside
  let F : Set ℂ := insert q (θ '' (G\{p}))
  have hpKG : p∈K∩G := by rw [ha]; exact mem_singleton p
  have hGout : G\{p}⊆Kᶜ := fun z hz hk=>hz.2 (ha ▸ (show z∈K∩G from ⟨hk,hz.1⟩))
  let B : Set ℂ := closure (θ '' (H\K))
  have hB : IsClosed B := isClosed_closure
  have hFB : Disjoint F B := by
    apply Set.disjoint_left.mpr
    intro w hw hwb
    rcases hw with e|⟨z,hz,rfl⟩
    · exact hqH (e ▸ hwb)
    · have hzw := E.theta_maps (hGout hz)
      have hcv : ContinuousAt φ (θ z) := E.phi_diff.continuousOn.continuousAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hzw)
      obtain ⟨seq,hseq,hlim⟩ := mem_closure_iff_seq_limit.mp hwb
      have he : φ (θ z)∈H := hH.mem_of_tendsto (hcv.tendsto.comp hlim)
        (Eventually.of_forall fun n=>by
          obtain ⟨x,hx,ex⟩ := hseq n
          change φ (seq n)∈H
          rw [←ex,E.right _ hx.2]; exact hx.1)
      rw [E.right _ (hGout hz)] at he
      exact disjoint_left.mp hGH hz.1 he
  obtain ⟨ρ,hρ,hLow⟩ := E.low hW hKW
  let r : ℝ := Real.exp ρ
  have hr : 1<r := Real.one_lt_exp_iff.mpr hρ
  let N : Set ℂ := ((ball 0 r ∪ (exterior∩φ⁻¹' W))\B)\{0}
  have hN : IsOpen N := (isOpen_ball.union
    (E.phi_diff.continuousOn.isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm) hW)).sdiff hB |>.sdiff isClosed_singleton
  have hFN : F⊆N := by
    intro w hw
    have hnotB := fun h=>disjoint_left.mp hFB hw h
    rcases hw with e|⟨z,hz,rfl⟩
    · have e' : w=q := e
      subst w
      exact ⟨⟨Or.inl (mem_ball_zero_iff.mpr (hq ▸ hr)),hnotB⟩,fun ez=>by
        have ez' : q=0 := ez
        simp [ez'] at hq⟩
    · have he := E.theta_maps (hGout hz)
      exact ⟨⟨Or.inr ⟨he,by change φ (θ z)∈W; rw [E.right _ (hGout hz)]; exact hGW hz.1⟩,
        hnotB⟩,fun e=>by
        change 1<‖θ z‖ at he
        have e' : θ z=0 := e
        norm_num [e'] at he⟩
  have h0N : (0:ℂ)∉N := fun e=>e.2 rfl
  have hqF : q∈F := Or.inl rfl
  have hatt : ∀ z∈F,z∈closedBall (0:ℂ) 1→z=q := fun z hz hzb=>by
    have he : z∈F∩closedBall (0:ℂ) 1 := ⟨hz,hzb⟩
    rw [hFball] at he
    exact he
  obtain ⟨C,hC,hCs,hCN,hFC,δ,hδ,hcap⟩ := avoiding_attached_fan_neighborhood_with_cap
    hF hFc hFf hFn hN hFN h0N hqF hq hatt
  have hCe : C⊆exterior := fun w hw=>lt_of_not_ge (fun e=>(hCN hw).2 (mem_closedBall_zero_iff.mpr e))
  let D : Set ℂ := φ '' C
  have hDe : D = Kᶜ∩θ⁻¹' C := by
    ext z; constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨E.phi_maps (hCe hw),?_⟩
      change θ (φ w)∈C
      rw [E.left _ (hCe hw)]; exact hw
    · intro hz
      exact ⟨θ z,hz.2,E.right _ hz.1⟩
  have hDo : IsOpen D := by rw [hDe]; exact E.theta_diff.continuousOn.isOpen_inter_preimage hK.isClosed.isOpen_compl hC
  have hDs : IsSimplyConnected D :=
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hC hCs
      (E.phi_diff.mono hCe) (E.phi_inj.mono hCe)
  refine ⟨D,hDo,hDs,?_,?_,δ,hδ,image_mono hcap⟩
  · intro z hz
    refine ⟨θ z,hFC ⟨Or.inr ⟨z,hz,rfl⟩,?_⟩,E.right _ (hGout hz)⟩
    intro he
    have ht := E.theta_maps (hGout hz)
    change 1<‖θ z‖ at ht
    have he' : θ z=q := he
    rw [he',hq] at ht
    exact (lt_irrefl _) ht
  · rintro z ⟨w,hw,rfl⟩
    have hwe := hCe hw
    have hwN := (hCN hw).1
    have hφW : φ w∈W := by
      rcases hwN.1.1 with h|h
      · exact hLow w hwe (mem_ball_zero_iff.mp h)
      · exact h.2
    refine ⟨⟨hφW,E.phi_maps hwe⟩,fun he=>?_⟩
    apply hwN.1.2
    exact subset_closure ⟨φ w,⟨he,E.phi_maps hwe⟩,E.left _ hwe⟩

/-- Version forgetting the entire circular cap at the attachment. -/
theorem physical_fan_avoiding_domain {K G H W : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hG : IsCompact G)
    (hGc : IsPreconnected G) (hGn : G.Nontrivial)
    (hfull : IsPreconnected (K∪G)ᶜ) {p q : ℂ} (ha : K∩G={p})
    (hq : ‖q‖=1) {U : Set ℂ} (hU : θ '' (G\{p})⊆U)
    (hside : ∀ w∈closure U,‖w‖=1→w=q)
    (hW : IsOpen W) (hKW : K⊆W) (hGW : G⊆W)
    (hH : IsClosed H) (hGH : Disjoint G H)
    (hqH : q∉closure (θ '' (H\K))) :
    ∃ D : Set ℂ, IsOpen D ∧ IsSimplyConnected D ∧ G\{p}⊆D ∧
      D⊆(W\K)\H := by
  obtain ⟨D,h1,h2,h3,h4,_,_,_⟩ := physical_fan_avoiding_domain_with_cap E hK hG hGc hGn hfull ha hq hU hside hW hKW hGW hH hGH hqH
  exact ⟨D,h1,h2,h3,h4⟩

end GeneralMultibrot.CanonicalFullContinuum
