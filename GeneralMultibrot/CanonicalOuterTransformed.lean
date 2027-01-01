/-
Private general-degree Multibrot.
Physical exterior of a bounded outer domain transformed by the normalized
exterior coordinate of one genuine full inner continuum. The image of the
outer complement, completed at zero, is a genuine full compact connected
nontrivial continuum inside the disk. No local-connectivity assumption.
-/
module
public import GeneralMultibrot.CanonicalPhysicalDomainTopology

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)

variable {K U G : Set ℂ} {φ θ : ℂ→ℂ}

def diskMinusZero : Set ℂ := ball (0:ℂ) 1 \ {0}
def sigma (θ : ℂ→ℂ) (z : ℂ) : ℂ := (θ z)⁻¹
def tau (φ : ℂ→ℂ) (v : ℂ) : ℂ := φ v⁻¹
def outerCore (U : Set ℂ) (φ : ℂ→ℂ) : Set ℂ :=
  {v | ‖v‖<1 ∧ (v=0 ∨ tau φ v∉U)}

lemma diskMinusZero_open : IsOpen diskMinusZero := isOpen_ball.sdiff isClosed_singleton

variable (E : ExteriorPair K φ θ)
include E

lemma ExteriorPair.sigma_maps : MapsTo (sigma θ) Kᶜ diskMinusZero := fun z hz => by
  have h := E.theta_maps hz
  have hn : θ z≠0 := norm_pos_iff.mp (one_pos.trans h)
  refine ⟨?_,?_⟩
  · rw [mem_ball_zero_iff,sigma,norm_inv]
    exact inv_lt_one_of_one_lt₀ h
  · exact inv_ne_zero hn

omit E in
lemma inv_exterior {v : ℂ} (hv : v∈diskMinusZero) : v⁻¹∈exterior := by
  change 1 < ‖v⁻¹‖
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hv.2)).mpr (mem_ball_zero_iff.mp hv.1)

lemma ExteriorPair.tau_maps : MapsTo (tau φ) diskMinusZero Kᶜ :=
  fun v hv=>E.phi_maps (inv_exterior hv)

lemma ExteriorPair.sigma_diff : DifferentiableOn ℂ (sigma θ) Kᶜ :=
  E.theta_diff.inv (fun z hz=>norm_pos_iff.mp (one_pos.trans (E.theta_maps hz)))
lemma ExteriorPair.tau_diff : DifferentiableOn ℂ (tau φ) diskMinusZero :=
  E.phi_diff.comp (differentiableOn_id.inv (fun _ hv=>hv.2)) (fun _ hv=>inv_exterior hv)

lemma ExteriorPair.tau_sigma (z : ℂ) (hz : z∈Kᶜ) : tau φ (sigma θ z)=z := by
  rw [tau,sigma,inv_inv,E.right z hz]
lemma ExteriorPair.sigma_tau (v : ℂ) (hv : v∈diskMinusZero) : sigma θ (tau φ v)=v := by
  rw [sigma,tau,E.left _ (inv_exterior hv),inv_inv]

lemma ExteriorPair.tau_deriv_ne (v : ℂ) (hv : v∈diskMinusZero) : deriv (tau φ) v≠0 :=
  TauCeti.deriv_ne_zero_of_injOn E.tau_diff diskMinusZero_open
    (fun w hw z hz e=>by rw [← E.sigma_tau _ hw,e,E.sigma_tau _ hz]) hv

lemma ExteriorPair.sigma_far : Tendsto (sigma θ) (cobounded ℂ) (𝓝 0) :=
  tendsto_inv₀_cobounded.comp E.theta_far
lemma ExteriorPair.tau_near_zero : Tendsto (tau φ) (𝓝[≠] (0:ℂ)) (cobounded ℂ) :=
  E.phi_far.comp tendsto_inv₀_nhdsNE_zero

/-- A sufficiently thin inner collar maps to a whole outer circular shell. -/
lemma ExteriorPair.near_outer_circle (hU : IsOpen U) (hKU : K⊆U) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ ∀ v∈diskMinusZero,r<‖v‖ → tau φ v∈U := by
  obtain ⟨ρ,hρ,hfar⟩ := E.low hU hKU
  refine ⟨Real.exp (-ρ),Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith),?_⟩
  intro v hv hr
  apply hfar _ (inv_exterior hv)
  rw [norm_inv,inv_lt_comm₀ (norm_pos_iff.mpr hv.2) (Real.exp_pos _),← Real.exp_neg]
  exact hr

/-- Transformed outer complement has a genuine compact full continuum
as its distinguished inner hole. -/
theorem ExteriorPair.outer_core_geometry (hU : IsOpen U) (hUb : IsBounded U)
    (hUc : IsPreconnected U) (hUfull : IsPreconnected Uᶜ)
    (hKc : IsClosed K) (hKU : K⊆U) :
    IsCompact (outerCore U φ) ∧ IsPreconnected (outerCore U φ) ∧
    IsPreconnected (outerCore U φ)ᶜ ∧ (outerCore U φ).Nontrivial ∧
    (0:ℂ)∈outerCore U φ := by
  let N := outerCore U φ
  obtain ⟨r,hr0,hr1,hnear⟩ := E.near_outer_circle hU hKU
  have N0 : (0:ℂ)∈N := ⟨by simp,Or.inl rfl⟩
  have hNbd : N⊆closedBall (0:ℂ) r := fun v hv => by
    rw [mem_closedBall_zero_iff]
    by_contra! h
    have hvb := hv.1
    rcases hv.2 with he|he
    · rw [he,norm_zero] at h; linarith
    · have hn : v≠0 := norm_pos_iff.mp (hr0.trans h)
      exact he (hnear v ⟨mem_ball_zero_iff.mpr hvb,hn⟩ h)
  have hNc : IsClosed N := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro v hv
    by_cases hv' : r<‖v‖
    · filter_upwards [continuous_norm.continuousAt.eventually_const_lt hv'] with w hw
      intro he
      exact (not_le.mpr hw) (mem_closedBall_zero_iff.mp (hNbd he))
    · have hvb : ‖v‖<1 := (not_lt.mp hv').trans_lt hr1
      have hn : v≠0 := fun he=>hv ⟨hvb,Or.inl he⟩
      have hτ : tau φ v∈U := by by_contra he; exact hv ⟨hvb,Or.inr he⟩
      have hvD : v∈diskMinusZero := ⟨mem_ball_zero_iff.mpr hvb,hn⟩
      have ht := E.tau_diff.continuousOn.continuousAt (diskMinusZero_open.mem_nhds hvD)
      filter_upwards [ht.eventually_mem (hU.mem_nhds hτ),isOpen_ne.mem_nhds hn] with w hw hw0
      intro he
      exact (he.2.resolve_left hw0) hw
  have hNcompact : IsCompact N := (isCompact_closedBall _ _).of_isClosed_subset hNc hNbd
  have hUK : Uᶜ⊆Kᶜ := compl_subset_compl.mpr hKU
  have hSigN : ∀ z∈Uᶜ,sigma θ z∈N := fun z hz => by
    have hs := E.sigma_maps (hUK hz)
    exact ⟨mem_ball_zero_iff.mp hs.1,Or.inr (by rw [E.tau_sigma z (hUK hz)]; exact hz)⟩
  have hNim : N = insert 0 (sigma θ '' Uᶜ) := by
    ext v
    constructor
    · intro hv
      rcases hv.2 with e|e
      · exact mem_insert_iff.mpr (Or.inl e)
      · by_cases h0 : v=0
        · exact mem_insert_iff.mpr (Or.inl h0)
        · have hvD : v∈diskMinusZero := ⟨mem_ball_zero_iff.mpr hv.1,h0⟩
          exact mem_insert_iff.mpr (Or.inr ⟨tau φ v,e,E.sigma_tau v hvD⟩)
    · rintro (rfl|⟨z,hz,rfl⟩)
      · exact N0
      · exact hSigN z hz
  have hNconn : IsPreconnected N := by
    have hm := hUfull.image (sigma θ) (E.sigma_diff.continuousOn.mono hUK)
    have hz : (0:ℂ)∈closure (sigma θ '' Uᶜ) := by
      refine mem_closure_of_tendsto E.sigma_far ?_
      filter_upwards [Bornology.isBounded_def.mp hUb] with z hz
      exact ⟨z,hz,rfl⟩
    rw [hNim]
    exact hm.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
  have hNn : N.Nontrivial := by
    obtain ⟨B,hB⟩ := hUb.exists_norm_le
    let z : ℂ := ((|B|+2:ℝ):ℂ)
    have hz : z∉U := fun h=>by have ht := hB z h
                               dsimp [z] at ht
                               rw [norm_real,Real.norm_of_nonneg (by positivity)] at ht
                               linarith [le_abs_self B]
    have hs := E.sigma_maps (hUK hz)
    exact ⟨0,N0,sigma θ z,hSigN z hz,(show sigma θ z≠0 from hs.2).symm⟩
  let X := sigma θ '' (U\K)
  have hXc : IsPreconnected X :=
    (E.conn_sdiff hKc hU hUc hKU).image _ (E.sigma_diff.continuousOn.mono (fun _ hz=>hz.2))
  have hXi : ∀ v∈diskMinusZero, tau φ v∈U → v∈X := fun v hv h =>
    ⟨tau φ v,⟨h,E.tau_maps hv⟩,E.sigma_tau v hv⟩
  have hXshell : ∀ v : ℂ, r<‖v‖ → ‖v‖<1 → v∈X :=
    fun v h1 h2=>hXi v ⟨mem_ball_zero_iff.mpr h2,norm_pos_iff.mp (hr0.trans h1)⟩
      (hnear v ⟨mem_ball_zero_iff.mpr h2,norm_pos_iff.mp (hr0.trans h1)⟩ h1)
  have hNfull : IsPreconnected Nᶜ := by
    have hx := pre_union hXc hr1 hXshell
    convert hx using 1
    ext v
    constructor
    · intro hv
      by_cases h : ‖v‖<1
      · have hn : v≠0 := fun e=>hv ⟨h,Or.inl e⟩
        exact Or.inl (hXi v ⟨mem_ball_zero_iff.mpr h,hn⟩
          (by by_contra e; exact hv ⟨h,Or.inr e⟩))
      · exact Or.inr (not_lt.mp h)
    · rintro (⟨z,hz,rfl⟩|hv) hV
      · have hs := E.sigma_maps hz.2
        exact (hV.2.resolve_left hs.2) (by rw [E.tau_sigma z hz.2]; exact hz.1)
      · exact (not_lt.mpr hv) hV.1
  exact ⟨hNcompact,hNconn,hNfull,hNn,N0⟩

end GeneralMultibrot.CanonicalFullContinuum
