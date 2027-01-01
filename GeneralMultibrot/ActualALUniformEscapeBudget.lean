/- Recovered scalar uniformity over a finite RELATIVE return horizon.
No period-dependent global-degree estimate. Conditional on the
actual physical Base/Cover and escaping terminal, as in the
underlying walk-loss theorem. Not yet revalidated. -/
module
public import GeneralMultibrot.ActualALEscapingWalkBudget
@[expose] public section
noncomputable section
open Set MeasureTheory ENNReal
open scoped Classical BigOperators
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.ActualALEscapingWalkBudget
namespace GeneralMultibrot.ActualALUniformEscapeBudget
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- One uniform threshold for all s≤S, independent of actual
absolute period, model, width, and the choice of physical leaves. -/
theorem actual_uniform_escape_budget (d S:ℕ)(hd:0<d)(T:ℕ→ℕ→ℕ→ℕ→ℕ){ε:ℝ}(hε:0<ε):
    ∃C:ℝ,0<C∧∀s≤S,∀(p:ℕ)[NeZero p],∀K Wout:ℝ,
      0<K→Wout≤K→4*C/ε≤p→4*C/ε≤K→
      ∀B:Base p s (d^s) 1 (2*K) Wout 53,
      ∀V:Cover B (T s),
      (∀ell,B.sTgt (B.seg ell (B.slen ell-1))=none)→
      B.μ.real univ≤ε*(p:ℝ)*K:=by
  choose C hC hB using fun j : Fin (S+1) =>
    actual_escaping_walk_budget j.val (d^j.val) (pow_pos hd _) (T j.val)
      (hCerr:=(by norm_num:0≤(53:ℝ))) hε
  let Cmax:ℝ:=1+∑ j : Fin (S+1),C j
  have hMax:0<Cmax:=by
    dsimp[Cmax]
    have hSum:0≤∑ j : Fin (S+1),C j:=Finset.sum_nonneg fun j _=>(hC j).le
    linarith
  refine ⟨Cmax,hMax,?_⟩
  intro s hs p hp K Wout hK hW hpc hKc B V hEsc
  letI:NeZero p:=hp
  let j : Fin (S+1):=⟨s,by omega⟩
  have hj:C j≤Cmax:=by
    have hSum:=Finset.single_le_sum (f:=C) (fun j _=>(hC j).le) (Finset.mem_univ j)
    dsimp[Cmax];linarith
  have hJ:4*C j/ε≤4*Cmax/ε:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num)) hε.le
  exact hB j p K Wout hK hW (hJ.trans hpc) (hJ.trans hKc) B V hEsc

/-- A physical bounded-satellite model only needs lag ≥ L; the
actual relative product gives the threshold on p. This scalar
wrapper leaves the physical occurrence of p to the tower theorem. -/
theorem actual_uniform_lag_cut (d S:ℕ)(hd:0<d)(T:ℕ→ℕ→ℕ→ℕ→ℕ){ε:ℝ}(hε:0<ε):
    ∃C:ℝ,0<C∧∃L:ℕ,0<L∧4*C/ε≤L∧∀s≤S,∀(p:ℕ)[NeZero p],∀K Wout:ℝ,
      L≤p→0<K→Wout≤K→4*C/ε≤K→
      ∀B:Base p s (d^s) 1 (2*K) Wout 53,
      ∀V:Cover B (T s),
      (∀ell,B.sTgt (B.seg ell (B.slen ell-1))=none)→
      B.μ.real univ≤ε*(p:ℝ)*K:=by
  obtain ⟨C,hC,hBound⟩:=actual_uniform_escape_budget d S hd T hε
  obtain ⟨n,hn⟩:=exists_nat_ge (4*C/ε)
  let L:=n+1
  have hL:4*C/ε≤(L:ℝ):=hn.trans (by dsimp[L];exact_mod_cast Nat.le_succ n)
  refine ⟨C,hC,L,by dsimp[L];omega,hL,?_⟩
  intro s hs p hp K Wout hLp hK hW hKc B V hEsc
  letI:NeZero p:=hp
  exact hBound s hs p K Wout hK hW (hL.trans (by exact_mod_cast hLp)) hKc B V hEsc

end GeneralMultibrot.ActualALUniformEscapeBudget
