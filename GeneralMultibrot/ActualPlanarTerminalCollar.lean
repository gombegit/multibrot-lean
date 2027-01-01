/- Physical endpoint incidence of actual harmonic terminal segments in
literal planar archipelagos. This supplies exactly the outer and inner
collar crossings used by the actual selected-terminal QA assembly. -/
module
public import GeneralMultibrot.ActualTerminalPhysicalWidth
public import GeneralMultibrot.ActualRouteFlanks

@[expose] public section
noncomputable section
open Set
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPlanarLevelArch GeneralMultibrot.ActualRouteFlanks
namespace GeneralMultibrot.ActualPlanarTerminalCollar
set_option maxHeartbeats 7000000

/-- Every positive actual first-hit roof is an interior island, never
the outer starting island. -/
theorem actual_planar_first_hit_inner {ι:Type} [Finite ι] {V:Set ℂ} {K:ι→ Set ℂ}
    (hV:TauCeti.IsJordanDomain V) (hK:∀i,TauCeti.IsJordanDomain (K i))
    (hNest:∀i,closure (K i)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))))
    {Λ:Type} (Z:Sys (planarArch hV hK hNest hDis) Λ) (x:Λ)
    (hOuter:Z.v x 0=some none) {j:ℕ} (hj:1≤j) (hH:Z.Hits x j):
    ∃i:ι,Z.v x (Z.M x j)=some (some i):=by
  have w:=hH.wk hj
  obtain ⟨J,hJ,_⟩:=w.at_d w.pos le_rfl
  cases J with
  | none=>exact False.elim (hit_ne hj hH.ex (hit_pos hj hH.ex) (hOuter.trans hJ.symm))
  | some i=>exact ⟨i,hJ⟩

/-- The first actual terminal starts outside V and ends in W whenever
all literal islands are compactly contained in W. -/
theorem actual_planar_first_terminal_endpoints {ι:Type} [Finite ι] {V W:Set ℂ} {K:ι→ Set ℂ}
    (hV:TauCeti.IsJordanDomain V) (hK:∀i,TauCeti.IsJordanDomain (K i))
    (hNest:∀i,closure (K i)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))))
    (hKW:∀i,closure (K i)⊆closure W)
    {Λ:Type} (Z:Sys (planarArch hV hK hNest hDis) Λ) (x:Λ)
    (hOuter:Z.v x 0=some none) (hH:Z.Hits x 1):
    Z.γ x (Z.c x (Z.M x 1-1))∉V∧Z.γ x (Z.d x (Z.M x 1-1))∈closure W:=by
  have w:=hH.wk (by decide:1≤1)
  obtain ⟨J,hJ,hStart⟩:=w.mem_c 0 w.pos
  have hEq:J=none:=Option.some.inj (hJ.symm.trans hOuter)
  subst J
  obtain ⟨i,hI⟩:=actual_planar_first_hit_inner hV hK hNest hDis Z x hOuter (by decide:1≤1) hH
  obtain ⟨J,hJ,hEnd⟩:=w.at_d w.pos le_rfl
  have he:J=some i:=Option.some.inj (hJ.symm.trans hI)
  subst J
  refine ⟨?_,hKW i hEnd⟩
  rw [actual_first_hit_index_one x hH,Nat.sub_self]
  exact hStart

/-- Every actual first-hit terminal into island i starts outside its
own true outer collar O_i. Its other endpoint lies on the actual
inner compact closure of K_i. All other islands have disjoint outer
collars and the new target is never the preceding island. -/
theorem actual_planar_terminal_collar_endpoints {ι:Type} [Finite ι] {V:Set ℂ} {K O:ι→ Set ℂ}
    (hV:TauCeti.IsJordanDomain V) (hK:∀i,TauCeti.IsJordanDomain (K i))
    (hNest:∀i,closure (K i)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))))
    (hKO:∀i,closure (K i)⊆O i) (hOV:∀i,O i⊆V)
    (hOD:Pairwise (fun i j=>Disjoint (closure (O i)) (closure (O j))))
    {Λ:Type} (Z:Sys (planarArch hV hK hNest hDis) Λ) (x:Λ)
    {j:ℕ} (hj:1≤j) (hH:Z.Hits x j) (i:ι)
    (hI:Z.v x (Z.M x j)=some (some i)):
    Z.γ x (Z.c x (Z.M x j-1))∉O i∧Z.γ x (Z.d x (Z.M x j-1))∈closure (K i):=by
  have w:=hH.wk hj
  have hM:Z.M x j-1<Z.M x j:=by have H:=w.pos;omega
  obtain ⟨J,hJ,hStart⟩:=w.mem_c _ hM
  obtain ⟨L,hL,hEnd⟩:=w.at_d w.pos le_rfl
  have he:L=some i:=Option.some.inj (hL.symm.trans hI)
  subst L
  refine ⟨?_,hEnd⟩
  cases J with
  | none=>exact fun h=>hStart (hOV i h)
  | some l=>
    have hne:l≠i:=by
      intro he
      exact hit_ne hj hH.ex hM (hJ.trans ((congrArg (fun j:ι=>some (some j)) he).trans hI.symm))
    intro h
    exact disjoint_left.1 (hOD hne) (subset_closure (hKO l hStart)) (subset_closure h)

end GeneralMultibrot.ActualPlanarTerminalCollar
