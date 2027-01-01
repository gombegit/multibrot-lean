/- Private GeneralMultibrot research development.
Actual attracting immediate basin after an arbitrary nonzero affine
normalization is contained in the actual critical-period Fatou component. -/
module
public import GeneralMultibrot.UnboundedBasinTransfer
public import GeneralMultibrot.FatouComponentCover

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.UnboundedBasinTransfer
namespace GeneralMultibrot.ActualAffineBasin
set_option maxHeartbeats 800000

theorem interior_of_iterate_interior {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ) {z : ℂ}
    (h : (criticalIter d c)^[n] z ∈ interior (filledJuliaSet d c)) :
    z∈interior (filledJuliaSet d c) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    have hp := preimage_interior_filled hd c
    rw [Function.iterate_succ_apply'] at h
    have hh : (criticalIter d c)^[n] z ∈ criticalIter d c ⁻¹' interior (filledJuliaSet d c) := h
    rwa [hp] at hh

theorem actual_affine_immediate_basin_subset {d p : ℕ} (hd : 2≤d) {c b δ : ℂ}
    (hb : b∈interior (filledJuliaSet d c)) (hδ : δ≠0)
    (hfix : (criticalIter d c)^[p] b=b) :
    let L : ℂ→ℂ := fun z=>b+δ*z
    let R : ℂ→ℂ := fun z=>((criticalIter d c)^[p] (L z)-b)/δ
    MapsTo L (immediateBasin R) (fatouComponent d c b) := by
  intro L R
  let F := (criticalIter d c)^[p]
  have hL : Continuous L := by dsimp [L];fun_prop
  have hSC : Function.Semiconj L R F := by
    intro z
    change b+δ*((F (L z)-b)/δ)=F (L z)
    field_simp [hδ]
    ring
  have hL0 : L 0=b := by simp [L]
  have hR0 : R 0=0 := by simp [R,hL0,hfix]
  have hB : MapsTo L (attractingBasin R) (interior (filledJuliaSet d c)) := by
    intro x hx
    change Tendsto (fun n : ℕ=>R^[n] x) atTop (𝓝 0) at hx
    have hLim := hL.continuousAt.tendsto.comp hx
    have hLim' : Tendsto (fun n : ℕ=>F^[n] (L x)) atTop (𝓝 b) := by
      rw [←hL0]
      exact hLim.congr (fun n=>hSC.iterate_right n x)
    obtain ⟨n,hn⟩ := (hLim'.eventually_mem (isOpen_interior.mem_nhds hb)).exists
    change ((criticalIter d c)^[p])^[n] (L x)∈interior (filledJuliaSet d c) at hn
    rw [←Function.iterate_mul] at hn
    exact interior_of_iterate_interior hd c _ hn
  have h0B : (0:ℂ)∈attractingBasin R := by
    change Tendsto (fun n : ℕ=>R^[n] 0) atTop (𝓝 0)
    have h : ∀ n : ℕ,R^[n] 0=0 := fun n=>Function.iterate_fixed hR0 n
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℂ)) atTop (𝓝 0))
  have h0I : (0:ℂ)∈immediateBasin R := mem_connectedComponentIn h0B
  have hP : IsPreconnected (L '' immediateBasin R) :=
    isPreconnected_connectedComponentIn.image _ hL.continuousOn
  have hbI : b∈L '' immediateBasin R := ⟨0,h0I,hL0⟩
  have hsub : L '' immediateBasin R⊆interior (filledJuliaSet d c) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hB (connectedComponentIn_subset _ _ hx)
  intro x hx
  exact hP.subset_connectedComponentIn hbI hsub (mem_image_of_mem L hx)

end GeneralMultibrot.ActualAffineBasin
