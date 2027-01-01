/-
Private general-degree Multibrot. The actual intrinsic ordinary AF
real intervals below a true ray pair are its complete two physical
side labels. This identifies the full ideal side, not just one test
angle or simulated cyclic order.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryCircleIntervals

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)

namespace ReflectedOrdinaryEnd
variable {θ P : ℂ→ℂ} {h : ℝ} (R : ReflectedOrdinaryEnd θ P h)

theorem axis_pair_intervals_match {a b : ℝ} (hab : a<b) (hb1 : b<a+1)
    {S T : Set ℂ} (hSc : IsPathConnected S) (hTc : IsPathConnected T)
    (hST : Disjoint S T)
    (hFull : S∪T=sphere (0:ℂ) 1\{R.axisPhase a,R.axisPhase b})
    (hComp : ∀ J : Set ℂ,J⊆sphere (0:ℂ) 1\{R.axisPhase a,R.axisPhase b}→
      IsPreconnected J→J⊆S∨J⊆T) :
    let A := R.axisPhase '' Ioo a b
    let B := R.axisPhase '' Ioo b (a+1)
    (A=S∧B=T)∨(A=T∧B=S) := by
  dsimp only
  let A := R.axisPhase '' Ioo a b
  let B := R.axisPhase '' Ioo b (a+1)
  obtain ⟨hAc,hBc,han,hbn,hAB,hUnion⟩ := R.actual_axis_phase_interval_partition hab hb1
  have hFull' : A∪B=S∪T := hUnion.trans hFull.symm
  have hSA : ∀ {x : ℂ},x∈S→x∈A∪B := fun hx=>hFull'.symm.subset (Or.inl hx)
  have hTB : ∀ {x : ℂ},x∈T→x∈A∪B := fun hx=>hFull'.symm.subset (Or.inr hx)
  have hA := hComp A (fun x hx=>hUnion.subset (Or.inl hx)) hAc
  have hB := hComp B (fun x hx=>hUnion.subset (Or.inr hx)) hBc
  rcases hA with hAS|hAT
  · rcases hB with hBS|hBT
    · obtain ⟨x,hx⟩ := hTc.nonempty
      exact False.elim (disjoint_left.mp hST ((hTB hx).elim (fun he=>hAS he) (fun he=>hBS he)) hx)
    · exact Or.inl ⟨subset_antisymm hAS (fun x hx=>(hSA hx).resolve_right fun he=>disjoint_left.mp hST hx (hBT he)),
        subset_antisymm hBT (fun x hx=>(hTB hx).resolve_left fun he=>disjoint_left.mp hST (hAS he) hx)⟩
  · rcases hB with hBS|hBT
    · exact Or.inr ⟨subset_antisymm hAT (fun x hx=>(hTB hx).resolve_right fun he=>disjoint_left.mp hST (hBS he) hx),
        subset_antisymm hBS (fun x hx=>(hSA hx).resolve_left fun he=>disjoint_left.mp hST hx (hAT he))⟩
    · obtain ⟨x,hx⟩ := hSc.nonempty
      exact False.elim (disjoint_left.mp hST hx ((hSA hx).elim (fun he=>hAT he) (fun he=>hBT he)))

/-- Any selected true intrinsic circle side admits the entire real
ideal interval representation with the two actual ordered marks, no
loss of deck phase. The complement is the other full interval. -/
theorem actual_ordinary_gap_intervals {x y : ℂ}
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hxy : x≠y)
    {S T : Set ℂ} (hSc : IsPathConnected S) (hTc : IsPathConnected T)
    (hST : Disjoint S T) (hFull : S∪T=sphere (0:ℂ) 1\{x,y})
    (hComp : ∀ J : Set ℂ,J⊆sphere (0:ℂ) 1\{x,y}→IsPreconnected J→J⊆S∨J⊆T) :
    ∃ a b : ℝ,a<b∧b<a+1∧
      ({R.axisPhase a,R.axisPhase b}:Set ℂ)={x,y}∧
      R.axisPhase '' Ioo a b=S∧R.axisPhase '' Ioo b (a+1)=T := by
  obtain ⟨a,ha⟩ := R.axisPhase_onto_sphere hx
  obtain ⟨z,hz⟩ := R.axisPhase_onto_sphere hy
  obtain ⟨n,hn,hn1⟩ := shifted_fundamental a z
  let b := z-(n:ℝ)
  have hba : a≤b := by dsimp [b];linarith
  have hba1 : b<a+1 := by dsimp [b];push_cast at hn1;linarith
  have hb : R.axisPhase b=y := by
    have he := R.axisPhase_period b n
    rw [show b+(n:ℝ)=z by dsimp [b];ring] at he
    exact he.symm.trans hz
  have hab : a<b := by
    by_contra he
    have hb' := le_antisymm (le_of_not_gt he) hba
    have heq : R.axisPhase a=y := by simpa [hb'] using hb
    exact hxy (ha.symm.trans heq)
  have hPair : ({R.axisPhase a,R.axisPhase b}:Set ℂ)={x,y} := by rw [ha,hb]
  have hFull' : S∪T=sphere (0:ℂ) 1\{R.axisPhase a,R.axisPhase b} := by rw [hPair];exact hFull
  have hComp' : ∀ J : Set ℂ,J⊆sphere (0:ℂ) 1\{R.axisPhase a,R.axisPhase b}→IsPreconnected J→J⊆S∨J⊆T := by
    rw [hPair];exact hComp
  rcases R.axis_pair_intervals_match hab hba1 hSc hTc hST hFull' hComp' with h|h
  · exact ⟨a,b,hab,hba1,hPair,h.1,h.2⟩
  · refine ⟨b,a+1,hba1,by linarith,?_,h.2,?_⟩
    · have hper : R.axisPhase (a+1)=R.axisPhase a := by
        simpa only [Int.cast_one] using R.axisPhase_period a 1
      rw [hper,ha,hb,pair_comm]
    · rw [←h.1]
      ext w;constructor
      · rintro ⟨t,ht,rfl⟩
        refine ⟨t-1,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
        simpa only [Int.cast_neg,Int.cast_one,sub_eq_add_neg] using R.axisPhase_period t (-1:ℤ)
      · rintro ⟨t,ht,rfl⟩
        refine ⟨t+1,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
        simpa only [Int.cast_one] using R.axisPhase_period t (1:ℤ)

end ReflectedOrdinaryEnd
end GeneralMultibrot.CanonicalFullContinuum
