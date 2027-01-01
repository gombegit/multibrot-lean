module

public import GeneralMultibrot.MisiurewiczDynamicalLC
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside

@[expose] public section

open Set Filter Topology Metric Complex Function Bornology
open TauCeti

namespace GeneralMultibrot.ActualJuliaJordanHull

set_option maxHeartbeats 1000000

/-- The filled Julia set is exactly its topological filled hull. -/
theorem actual_filledHull_filledJulia {d : ℕ} (hd : 2≤d) (c : ℂ) :
    filledHull (filledJuliaSet d c)=filledJuliaSet d c := by
  apply filledHull_eq_self (filledJuliaSet_compl_connected hd c).isPreconnected
  intro h
  have hb := (isCompact_filledJuliaSet hd c).isBounded.union h
  rw [union_compl_self] at hb
  exact NormedSpace.unbounded_univ ℝ ℂ hb

/-- Every physical Jordan curve in the actual filled Julia set encloses
only points in its filled interior. This is a consequence of fullness,
not of local connectivity or an assumed conformal model. -/
theorem actual_jordan_inside_filled {d : ℕ} (hd : 2≤d) {c : ℂ} {C : Set ℂ}
    (hC : IsJordanCurve C) (hsub : C⊆filledJuliaSet d c) :
    filledHull C\C⊆interior (filledJuliaSet d c) := by
  have h := (filledHull_mono hsub).trans (show filledHull (filledJuliaSet d c)⊆filledJuliaSet d c by
    rw [actual_filledHull_filledJulia hd])
  rw [← hC.interior_filledHull]
  exact interior_mono h

/-- A Jordan loop in the closure of one physical Fatou component,
meeting that component, has its entire bounded inside in that same
component. Fullness gives the filled interior; connectedness and an
actual frontier contact select the component. -/
theorem actual_jordan_inside_fatou_component {d : ℕ} (hd : 2≤d) {c z : ℂ}
    {C : Set ℂ} (hC : IsJordanCurve C)
    (hsub : C⊆closure (connectedComponentIn (interior (filledJuliaSet d c)) z))
    (hcontact : (C∩connectedComponentIn (interior (filledJuliaSet d c)) z).Nonempty) :
    filledHull C\C⊆connectedComponentIn (interior (filledJuliaSet d c)) z := by
  let U := connectedComponentIn (interior (filledJuliaSet d c)) z
  let D := filledHull C\C
  have hUsub : U⊆filledJuliaSet d c := (connectedComponentIn_subset _ _).trans interior_subset
  have hCsub : C⊆filledJuliaSet d c :=
    hsub.trans (closure_minimal hUsub (isClosed_filledJuliaSet hd c))
  have hDsub : D⊆interior (filledJuliaSet d c) := actual_jordan_inside_filled hd hC hCsub
  obtain ⟨w,hwC,hwU⟩ := hcontact
  have hUopen : IsOpen U := isOpen_interior.connectedComponentIn
  have hwD : w∈closure D := by
    have hh : w∈frontier D := by rwa [hC.frontier_filledHull_sdiff]
    exact hh.1
  obtain ⟨v,hvU,hvD⟩ := mem_closure_iff_nhds.1 hwD U (hUopen.mem_nhds hwU)
  have hDconn := hC.isConnected_filledHull_sdiff.isPreconnected
  have heq : U=connectedComponentIn (interior (filledJuliaSet d c)) v := connectedComponentIn_eq hvU
  change D⊆U
  rw [heq]
  exact hDconn.subset_connectedComponentIn hvD hDsub


/-- A compact filled Julia set with empty interior contains no actual
Jordan curve. In particular all Misiurewicz filled Julia sets have
this no-loop property, independent of their external coding. -/
theorem actual_empty_interior_no_jordan {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hEmpty : interior (filledJuliaSet d c)=∅) :
    ∀ C : Set ℂ,C⊆filledJuliaSet d c→¬IsJordanCurve C := by
  intro C hsub hC
  obtain ⟨x,hx⟩ := hC.nonempty_filledHull_sdiff
  have h := actual_jordan_inside_filled hd hC hsub hx
  rwa [hEmpty] at h

/-- At true Misiurewicz parameters, all actual Jordan loops are excluded. -/
theorem misiurewicz_no_jordan {d m p : ℕ} (hd : 2≤d) (hp : 0<p)
    {c w : ℂ} (hw : orbitPoint d c c m=w) (hfix : orbitPoint d c w p=w)
    (hrep : 1<‖cycleMultiplier d c w p‖) :
    ∀ C : Set ℂ,C⊆filledJuliaSet d c→¬IsJordanCurve C :=
  actual_empty_interior_no_jordan hd
    (GeneralMultibrot.FinitePostcriticalDynamics.misiurewicz_filled_interior_empty hd hp hw hfix hrep)

end GeneralMultibrot.ActualJuliaJordanHull
