/-
Exact relative complete invariance of an existing connected little
filled set inside another genuine degree-d critical-return component.
All d actual preimages of a regular target already occur in the old
filled set, by exact fiber cardinality; the critical fiber is a
singleton. No straightening or local connectivity is assumed.
-/
module
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.ActualLittleConnected
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualLittleFillPreimageEquality
set_option maxHeartbeats 1000000

/-- An old filled set lies in the new filled set whenever it lies in
the new actual source, by exact return invariance. -/
theorem old_little_fill_subset_new {d n : ℕ} {c : ℂ}
    (L₁ L₂ : LittleReturn d c n) (hSub : littleFill L₁⊆L₂.U) :
    littleFill L₁⊆littleFill L₂ := by
  intro z hz
  have hInv : MapsTo ((criticalIter d c)^[n]) (littleFill L₁) (littleFill L₁) :=
    fun _ hz=>littleFill_return_invariant L₁ hz
  intro j
  exact hSub ((hInv.iterate j) hz)

/-- A new actual source cannot contain any extra preimage of an old
filled-set point, for either a regular target or the sole critical
value. -/
theorem old_little_fill_complete_in_new_source {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c : ℂ} (L₁ L₂ : LittleReturn d c n)
    (hU₁ : L₁.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L₁.V) 0)
    (hU₂ : L₂.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L₂.V) 0)
    (hVc₁ : IsPreconnected L₁.V) (hVc₂ : IsPreconnected L₂.V)
    (hVb₁ : Bornology.IsBounded L₁.V) (hVb₂ : Bornology.IsBounded L₂.V)
    (hVf₁ : IsPreconnected L₁.Vᶜ) (hVf₂ : IsPreconnected L₂.Vᶜ)
    (hSkip₁ : ∀ z∈L₁.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (hSkip₂ : ∀ z∈L₂.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0 : (0:ℂ)∈littleFill L₁) (hSub : littleFill L₁⊆L₂.U) :
    L₂.U∩(((criticalIter d c)^[n]) ⁻¹' littleFill L₁)=littleFill L₁ := by
  let F := (criticalIter d c)^[n]
  let K := littleFill L₁
  have hK₁U : K⊆L₁.U := littleFill_subset_U L₁
  have hK₁V : K⊆L₁.V := hK₁U.trans (subset_closure.trans L₁.closureIn)
  have hK₂V : K⊆L₂.V := hSub.trans (subset_closure.trans L₂.closureIn)
  have h0V₁ : F 0∈L₁.V := L₁.maps (hK₁U h0)
  have h0V₂ : F 0∈L₂.V := L₂.maps (hSub h0)
  have hOld (z : ℂ) (hz : z∈L₁.U) (hy : F z∈K) : z∈K := by
    intro j
    cases j with
    | zero => simpa using hz
    | succ j => rw [iterate_succ_apply]; exact hy j
  refine subset_antisymm ?_ (fun z hz=>⟨hSub hz,littleFill_return_invariant L₁ hz⟩)
  rintro z ⟨hz,hy⟩
  let y := F z
  by_cases he : y=F 0
  · have hUnique := critical_return_fiber_unique hd c hn L₂.Vopen hVb₂ hVf₂ h0V₂
      (hU₂ ▸ hSkip₂)
    have hz0 := hUnique z (hU₂ ▸ hz) he
    exact hz0.symm ▸ h0
  · let A : Set ℂ := {w | w∈L₁.U ∧ F w=y}
    let B : Set ℂ := {w | w∈L₂.U ∧ F w=y}
    have hAK : A⊆K := fun w hw=>hOld w hw.1 (by rw [hw.2]; exact hy)
    have hAB : A⊆B := fun w hw=>⟨hSub (hAK hw),hw.2⟩
    have hAc : A.ncard=d := by
      change {w | w∈L₁.U ∧ (criticalIter d c)^[n] w=y}.ncard=d
      rw [Set.ncard_ofPred,hU₁]
      exact critical_return_fiber_natCard hd c hn L₁.Vopen hVc₁ hVb₁ hVf₁ h0V₁
        (hU₁ ▸ hSkip₁) (hK₁V hy) he
    have hBc : B.ncard=d := by
      change {w | w∈L₂.U ∧ (criticalIter d c)^[n] w=y}.ncard=d
      rw [Set.ncard_ofPred,hU₂]
      exact critical_return_fiber_natCard hd c hn L₂.Vopen hVc₂ hVb₂ hVf₂ h0V₂
        (hU₂ ▸ hSkip₂) (hK₂V hy) he
    have hBfin : B.Finite := finite_of_ncard_ne_zero (by rw [hBc]; omega)
    have heAB : A=B := eq_of_subset_of_ncard_le hAB (by rw [hAc,hBc]) hBfin
    apply hAK
    rw [heAB]
    exact ⟨hz,rfl⟩

end GeneralMultibrot.ActualLittleFillPreimageEquality
