/-
Private general-degree Multibrot. Full open neighborhoods of a genuine
compact full continuum from its ordinary exterior chart, and an avoiding
simply connected neighborhood of a fan punctured at its single circular
attachment point. No global circular-domain uniformization is assumed.
-/
module
public import GeneralMultibrot.CanonicalFanComponent
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)

lemma closed_exterior_preconnected {r : ℝ} (hr : 0<r) :
    IsPreconnected {w : ℂ|r≤‖w‖} := by
  let S : Set (ℝ × ℂ) := Ici r ×ˢ sphere 0 1
  let g : ℝ × ℂ→ℂ := fun z=>(z.1:ℂ)*z.2
  have hS : IsPreconnected S := isPreconnected_Ici.prod
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ) 1)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have e : g '' S={w : ℂ|r≤‖w‖} := by
    ext z; constructor
    · rintro ⟨⟨s,w⟩,hw,rfl⟩
      change r≤‖(s:ℂ)*w‖
      rw [norm_mul,norm_real,Real.norm_of_nonneg (hr.le.trans hw.1),mem_sphere_zero_iff_norm.mp hw.2,mul_one]
      exact hw.1
    · intro hz
      have hzn : 0<‖z‖ := hr.trans_le hz
      have hz0 : (‖z‖:ℂ)≠0 := by exact_mod_cast hzn.ne'
      refine ⟨(‖z‖,z/(‖z‖:ℂ)),⟨hz,?_⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_div,norm_real,Real.norm_of_nonneg hzn.le,div_self hzn.ne']
      · dsimp [g]; field_simp
  rw [← e]; exact hS.image _ hg.continuousOn

/-- Every prescribed open neighborhood of a full nondegenerate compact
continuum contains a bounded full open neighborhood of that continuum.
The actual exterior conformal chart gives it without any LC. -/
theorem full_open_neighborhood {K V : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hKf : IsPreconnected Kᶜ) (hKn : K.Nontrivial) (hV : IsOpen V) (hKV : K⊆V) :
    ∃ O : Set ℂ,IsOpen O ∧ IsBounded O ∧ IsPreconnected Oᶜ ∧ K⊆O ∧ O⊆V := by
  obtain ⟨φ,θ,E⟩ := exterior_pair_exists hK hKc hKf hKn
  obtain ⟨ρ,hρ,hLow⟩ := E.low hV hKV
  let r := Real.exp ρ
  have hr : 1<r := Real.one_lt_exp_iff.mpr hρ
  let O : Set ℂ := K∪{z|z∈Kᶜ ∧ ‖θ z‖<r}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hz with hz|hz
    · filter_upwards [E.near hz hr] with w hw
      by_cases h : w∈K
      · exact Or.inl h
      · exact Or.inr ⟨h,hw h⟩
    · have hc : ContinuousAt θ z := E.theta_diff.continuousOn.continuousAt
        (hK.isClosed.isOpen_compl.mem_nhds hz.1)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz.1,hc.norm.eventually_lt_const hz.2]
        with w hwK hwr
      exact Or.inr ⟨hwK,hwr⟩
  obtain ⟨B,hB⟩ := E.phi_bdd r
  have hOb : IsBounded O := hK.isBounded.union (isBounded_closedBall.subset fun z hz=>by
    have e := hB (θ z) (E.theta_maps hz.1) hz.2
    rwa [E.right _ hz.1,← mem_closedBall_zero_iff] at e)
  have hOe : Oᶜ=φ '' {w|r≤‖w‖} := by
    ext z; constructor
    · intro hz
      have hzK : z∈Kᶜ := fun e=>hz (Or.inl e)
      have hθ : r≤‖θ z‖ := not_lt.mp (fun e=>hz (Or.inr ⟨hzK,e⟩))
      exact ⟨θ z,hθ,E.right _ hzK⟩
    · rintro ⟨w,hw,rfl⟩
      have hwEx : w∈exterior := hr.trans_le hw
      have hwK := E.phi_maps hwEx
      intro h
      rcases h with h|h
      · exact hwK h
      · have he := h.2; rw [E.left _ hwEx] at he; exact (not_lt_of_ge hw) he
  have hOc : IsPreconnected Oᶜ := by
    rw [hOe]
    exact (closed_exterior_preconnected (one_pos.trans hr)).image _
      (E.phi_diff.continuousOn.mono (fun w hw=>hr.trans_le hw))
  refine ⟨O,hO,hOb,hOc,subset_union_left,?_⟩
  intro z hz
  rcases hz with hz|hz
  · exact hKV hz
  · have e := hLow (θ z) (E.theta_maps hz.1) hz.2
    rwa [E.right _ hz.1] at e

/-- The actual full fan in the ordinary exterior coordinate admits one
simply connected punctured neighborhood avoiding every compact obstacle
whose complement is included in the prescribed open neighborhood. -/
theorem avoiding_attached_fan_neighborhood_with_cap {F V : Set ℂ} (hF : IsCompact F)
    (hFc : IsPreconnected F) (hFf : IsPreconnected Fᶜ) (hFn : F.Nontrivial)
    (hV : IsOpen V) (hFV : F⊆V) (h0V : (0:ℂ)∉V) {p : ℂ}
    (hp : p∈F) (hpN : ‖p‖=1) (hatt : ∀ z∈F,z∈closedBall (0:ℂ) 1→z=p) :
    ∃ C : Set ℂ,IsOpen C ∧ IsSimplyConnected C ∧ C⊆V\closedBall (0:ℂ) 1 ∧ F\{p}⊆C ∧
      ∃ δ>0, ball p δ\closedBall (0:ℂ) 1⊆C := by
  obtain ⟨O,hO,hOb,hOc,hFO,hOV⟩ := full_open_neighborhood hF hFc hFf hFn hV hFV
  have hmeet : (Oᶜ∩closedBall (0:ℂ) 1).Nonempty :=
    ⟨0,fun e=>h0V (hOV e),mem_closedBall_self zero_le_one⟩
  obtain ⟨C,hC,hCs,hCU,hFC,δ,hδ,hcap⟩ := attached_fan_component_with_cap hF hFc hO hOb hFO hOc hmeet hp hpN hatt
  exact ⟨C,hC,hCs,hCU.trans (sdiff_subset_sdiff_left hOV),hFC,δ,hδ,hcap⟩

/-- Version forgetting the actual marked exterior cap. -/
theorem avoiding_attached_fan_neighborhood {F V : Set ℂ} (hF : IsCompact F)
    (hFc : IsPreconnected F) (hFf : IsPreconnected Fᶜ) (hFn : F.Nontrivial)
    (hV : IsOpen V) (hFV : F⊆V) (h0V : (0:ℂ)∉V) {p : ℂ}
    (hp : p∈F) (hpN : ‖p‖=1) (hatt : ∀ z∈F,z∈closedBall (0:ℂ) 1→z=p) :
    ∃ C : Set ℂ,IsOpen C ∧ IsSimplyConnected C ∧ C⊆V\closedBall (0:ℂ) 1 ∧ F\{p}⊆C := by
  obtain ⟨C,h1,h2,h3,h4,_,_,_⟩ := avoiding_attached_fan_neighborhood_with_cap hF hFc hFf hFn hV hFV h0V hp hpN hatt
  exact ⟨C,h1,h2,h3,h4⟩

end GeneralMultibrot.CanonicalFullContinuum
