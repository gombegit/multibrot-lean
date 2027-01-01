/- Concrete unit-cap label adapter: one actual holomorphic anchored cycle, the actual finite prefix theorem, and genuine finite center disks supply the Branch and near/disk mark inputs of the ordinary loop theorem. -/
module
public import GeneralMultibrot.ActualContainCenterNearest
public import GeneralMultibrot.UnboundedActualCenterWind
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualCenterWind
namespace GeneralMultibrot.ActualContainRadialSteps
set_option maxHeartbeats 1500000

/-- Shift the actual anchored center branch once so label 0 is the
critical-value attracting phase. The full actual Branch conditions
on the true unit disk and the final half disk follow from one common
actual analytic extension and L41 finite-prefix injection. -/
theorem actual_unit_cap_shifted_branches {d n N:ℕ}(hn:0<n)(hN:2*n≤N)
    {ζ:ℂ}(hζ:‖ζ‖=1){ε:ℝ}(hε:0<ε)(hε1:ε≤1)
    {c Z:ℂ → ℂ}(hc:AnalyticOnNhd ℂ c (ball (0:ℂ) 1∪ball ζ ε))
    (hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball ζ ε))
    (hPer:∀μ∈ball (0:ℂ) 1∪ball ζ ε,ExactPeriodicPoint d (c μ) (Z μ) n)
    (hPrefix:∀μ∈ball (0:ℂ) 1∪ball ζ ε,μ≠0  →  InjOn (fun j:ℕ=>criticalOrbit d (c μ) j) (Iic N)):
    let w:=fun i:Fin n=>fun μ=>orbitPoint d (c μ) (orbitPoint d (c μ) (Z μ) 1) i.val
    Branch d n (ball (0:ℂ) 1) c w∧Branch d n (last ζ ε '' ball (0:ℂ) 1) c w:=by
  dsimp only
  let Z₁:ℂ → ℂ:=fun μ=>orbitPoint d (c μ) (Z μ) 1
  have hZ₁:AnalyticOnNhd ℂ Z₁ (ball (0:ℂ) 1∪ball ζ ε):=fun μ hμ=>
    (analyticAt_orbitPoint_joint d 1 (c μ,Z μ)).comp_of_eq ((hc μ hμ).prod (hZ μ hμ)) rfl
  have hp:∀μ∈ball (0:ℂ) 1∪ball ζ ε,ExactPeriodicPoint d (c μ) (Z₁ μ) n:=fun μ hμ=>exact_periodic_shift (hPer μ hμ) 1
  have hC:Branch d n (ball (0:ℂ) 1∪ball ζ ε) c (fun i:Fin n=>fun μ=>orbitPoint d (c μ) (Z₁ μ) i.val):=
    actual_branch_from_cycle_labels hn hN hc hZ₁ hp hPrefix
  have hSub:∀μ∈last ζ ε '' ball (0:ℂ) 1,μ∈ball (0:ℂ) 1∪ball ζ ε:=by
    rintro _ ⟨t,ht,rfl⟩;exact Or.inr (last_domain hζ hε hε1 ht).1
  have restrict {S T:Set ℂ}{w:Fin n → ℂ → ℂ}(h:Branch d n S c w)(hST:T⊆S):Branch d n T c w:=
    ⟨h.holo.mono hST,fun i=>(h.wholo i).mono hST,fun μ hμ=>h.periodic μ (hST hμ),fun μ hμ=>h.distinct μ (hST hμ),
      fun μ hμ=>h.orbit_distinct μ (hST hμ),fun μ hμ=>h.orbit_avoid μ (hST hμ)⟩
  exact ⟨restrict hC subset_union_left,restrict hC hSub⟩

/-- The actual initial near-cycle estimate holds for the same labels
on the unit/cap analytic extension (using its exact agreement on the
unit disk with the actual conformal multiplier map). -/
theorem actual_unit_cap_shifted_near {d n:ℕ}(hd:2≤d){c₀:ℂ}(A:HyperbolicMultiplierChart d n c₀)
    {c Z:ℂ → ℂ}{ζ:ℂ}{ε:ℝ}(hEq:EqOn c A.ψ (ball (0:ℂ) 1))
    (hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball ζ ε))(hZ0:Z 0=0)
    (hPer:∀μ∈ball (0:ℂ) 1∪ball ζ ε,ExactPeriodicPoint d (c μ) (Z μ) n∧cycleMultiplier d (c μ) (Z μ) n=μ^(d-1))
    {μ:ℂ}(hμ:μ∈ball (0:ℂ) 1){i:ℕ}(hi:0 < i){j:ℕ}(hj:j<n)(hne:j≠(i-1)%n):
    let w:=fun l:ℕ=>orbitPoint d (c μ) (orbitPoint d (c μ) (Z μ) 1) l
    ‖criticalOrbit d (c μ) i-w ((i-1)%n)‖≤4*‖μ‖/(1-‖μ‖)^2*‖w j-w ((i-1)%n)‖:=by
  have hp:∀ν∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ ν) (Z ν) n∧cycleMultiplier d (A.ψ ν) (Z ν) n=ν^(d-1):=by
    intro ν hν;rw [←hEq hν];exact hPer ν (Or.inl hν)
  dsimp only
  rw [hEq hμ]
  exact actual_near_shifted_cycle_labels hd A (hZ.mono subset_union_left) hZ0 hp hμ hi hj hne

/-- Exact initial disk centers and nearest radii for the chosen
shifted label system. For critical mark i=1 the physical disk lies
in the original cap, while marks 2,…,n lie in the union of the
excluded phase disks supplied by the actual center enclosure. -/
theorem actual_center_disk_label_inputs {d n:ℕ}{c₀:ℂ}(hC:IsCenter d c₀ n)(hn2:1<n)
    {S:ℝ}(hS:1≤S){U A₀:Set ℂ}
    (hD1:closedBall (orbitPoint d c₀ 0 1) (spacing (centerMarks d c₀) (orbitPoint d c₀ 0 1)/(16*S))⊆U)
    (hD:∀i:Fin n,i.val≠1  →  closedBall (orbitPoint d c₀ 0 i.val) (spacing (centerMarks d c₀) (orbitPoint d c₀ 0 i.val)/(16*S))⊆A₀):
    let mark:=fun i:ℕ=>(⟨(i-1)%n,Nat.mod_lt _ hC.1⟩:Fin n)
    let w:=fun i:Fin n=>orbitPoint d c₀ (orbitPoint d c₀ 0 1) i.val
    ∃ near:ℕ → Fin n,(∀i:ℕ,near i≠mark i)∧
      closedBall (w (mark 1)) (‖w (near 1)-w (mark 1)‖/(16*S))⊆U∧
      (∀i:ℕ,2 ≤ i  →  i ≤ n  →  closedBall (w (mark i)) (‖w (near i)-w (mark i)‖/(16*S))⊆A₀):=by
  dsimp only
  let mark:ℕ → Fin n:=fun i=>⟨(i-1)%n,Nat.mod_lt _ hC.1⟩
  let w:Fin n → ℂ:=fun i=>orbitPoint d c₀ (orbitPoint d c₀ 0 1) i.val
  have hW:centerMarks d c₀=range (fun i:Fin n=>orbitPoint d c₀ 0 i.val):=by
    rw [centerMarks_eq hC]
    ext z;constructor
    · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩;exact ⟨i.val,i.isLt,rfl⟩
  obtain ⟨j,hj⟩:=actual_shifted_center_nearest hC hn2
  let near:ℕ → Fin n:=fun i=>j (mark i)
  have hWmark:∀i:ℕ,0 < i  →  w (mark i)=orbitPoint d c₀ 0 (i%n):=fun i hi=>actual_shifted_positive_mark_center hC hi
  have hWnear:∀i:ℕ,‖w (near i)-w (mark i)‖=spacing (centerMarks d c₀) (w (mark i)):=by
    intro i;rw [hW];exact (hj (mark i)).2
  refine ⟨near,fun i=>(hj (mark i)).1,?_,?_⟩
  · change closedBall (w (mark 1)) (‖w (near 1)-w (mark 1)‖/(16*S))⊆U
    rw [hWnear,hWmark 1 one_pos,Nat.mod_eq_of_lt hn2]
    exact hD1
  · intro i hi hin
    let j':Fin n:=⟨i%n,Nat.mod_lt _ hC.1⟩
    have hj':j'.val≠1:=by
      dsimp [j'];by_cases hh:i < n
      · rw [Nat.mod_eq_of_lt hh];omega
      · have he:i=n:=by omega
        rw [he,Nat.mod_self];omega
    change closedBall (w (mark i)) (‖w (near i)-w (mark i)‖/(16*S))⊆A₀
    rw [hWnear,hWmark i (by omega)]
    exact hD j' hj'

end GeneralMultibrot.ActualContainRadialSteps
