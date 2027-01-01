/- Exact arbitrarily small polynomial-like neighborhoods of a genuine
little fill by finite nested pullbacks. No uniform a priori bound is
asserted for this reference-level local shrinking. -/
module
public import GeneralMultibrot.ActualReturnAnalyticCollars
public import GeneralMultibrot.ActualReturnDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualMarkedPreimageIsolation
namespace GeneralMultibrot.ActualGRLocalReturnShrink
set_option maxHeartbeats 1600000

structure MarkedReturnData (d n:ℕ)(c:ℂ) where
  L:LittleReturn d c n
  component:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0
  connected:IsPreconnected L.V
  bounded:Bornology.IsBounded L.V
  full:IsPreconnected L.Vᶜ
  skip : ∀ z ∈ L.U, ∀ i : ℕ, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0
  zero:(0:ℂ)∈littleFill L

/-- A full actual proper return may be pulled back once inside its old
source, with the exact same little fill and one fewer collar. -/
def MarkedReturnData.shrink {d n:ℕ}{c:ℂ}(hd:2≤d)(hn:0<n)(R:MarkedReturnData d n c):MarkedReturnData d n c:=by
  let f:ℂ→ℂ:=(criticalIter d c)^[n]
  let U:=R.L.U∩f⁻¹' R.L.U
  let V:=R.L.U
  have h0:0∈R.L.U:=littleFill_subset_U R.L R.zero
  have hF0:f 0∈R.L.U:=littleFill_subset_U R.L (littleFill_return_invariant R.L R.zero)
  have h0U:(0:ℂ)∈U:=⟨h0,hF0⟩
  have hO:IsOpen U:=R.L.Uopen.inter (R.L.Uopen.preimage (return_continuous d c n))
  have hVc:IsPreconnected R.L.U:=R.component ▸ isPreconnected_connectedComponentIn
  have hVb:Bornology.IsBounded R.L.U:=R.L.compactClosure.isBounded.subset subset_closure
  have hVf:IsPreconnected R.L.Uᶜ:=R.component ▸ actual_return_source_full hd R.L.Vopen R.bounded R.full
  have hUnique(z:ℂ)(hz:z∈R.L.U)(he:f z=f 0):z=0:=by
    apply critical_return_fiber_unique hd c hn R.L.Vopen R.bounded R.full (R.L.maps h0) (R.component ▸ R.skip) z (R.component ▸ hz) he
  have hCon:IsPreconnected U:= proper_preimage_connected_of_one_fiber (return_continuous d c n)
    (iterate_isOpenMap hd c n) R.L.Uopen (fun K hK hKV=>return_preimage_compact R.L hK hKV)
    h0 hUnique R.L.Uopen hVc (subset_closure.trans R.L.closureIn) hF0
  have hComp:U=connectedComponentIn (f⁻¹' V) 0:=by
    apply subset_antisymm (hCon.subset_connectedComponentIn h0U inter_subset_right)
    have hUpre:connectedComponentIn (f⁻¹' V) 0⊆R.L.U:=by
      rw [R.component]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hF0) ((connectedComponentIn_subset _ _).trans (preimage_mono (subset_closure.trans R.L.closureIn)))
    exact fun z hz=>⟨hUpre hz,connectedComponentIn_subset _ _ hz⟩
  let K:=R.L.U∩f⁻¹' closure R.L.U
  have hK:IsCompact K:=return_preimage_compact R.L R.L.compactClosure R.L.closureIn
  have hUK:U⊆K:=inter_subset_inter_right _ (preimage_mono subset_closure)
  have hCl:closure U⊆V:=(closure_minimal hUK hK.isClosed).trans inter_subset_left
  have hClC:IsCompact (closure U):=hK.of_isClosed_subset isClosed_closure (closure_minimal hUK hK.isClosed)
  have hFr(z:ℂ)(hz:z∈frontier U):f z∉V:=by
    intro hfz
    rw [hO.frontier_eq] at hz
    exact hz.2 ⟨hCl hz.1,hfz⟩
  let L':LittleReturn d c n:=⟨U,V,hO,R.L.Uopen,hClC,hCl,inter_subset_right,hFr,
    fun z hz=>R.L.noncritical z hz.1⟩
  have h0':(0:ℂ)∈littleFill L':=by
    intro j
    refine ⟨R.zero j,?_⟩
    change f (f^[j] 0)∈R.L.U
    exact (iterate_succ_apply' f j 0) ▸ R.zero (j+1)
  exact ⟨L',hComp,hVc,hVb,hVf,fun z hz=>R.skip z hz.1,h0'⟩

lemma MarkedReturnData.shrink_V_eq {d n:ℕ}{c:ℂ}(hd:2≤d)(hn:0<n)(R:MarkedReturnData d n c):
    (R.shrink hd hn).L.V=R.L.U:=rfl
lemma MarkedReturnData.shrink_U_eq {d n:ℕ}{c:ℂ}(hd:2≤d)(hn:0<n)(R:MarkedReturnData d n c):
    (R.shrink hd hn).L.U=R.L.U∩((criticalIter d c)^[n])⁻¹' R.L.U:=rfl

lemma MarkedReturnData.shrink_fill_eq {d n:ℕ}{c:ℂ}(hd:2≤d)(hn:0<n)(R:MarkedReturnData d n c):
    littleFill (R.shrink hd hn).L=littleFill R.L:=by
  ext z
  constructor
  · intro hz j;exact (hz j).1
  · intro hz j
    refine ⟨hz j,?_⟩
    change (criticalIter d c)^[n] (((criticalIter d c)^[n])^[j] z)∈R.L.U
    exact (iterate_succ_apply' ((criticalIter d c)^[n]) j z) ▸ hz (j+1)

def MarkedReturnData.shrinkIter {d n:ℕ}{c:ℂ}(R:MarkedReturnData d n c)(hd:2≤d)(hn:0<n):ℕ→MarkedReturnData d n c
  | 0 => R
  | j + 1 => (R.shrinkIter hd hn j).shrink hd hn

lemma MarkedReturnData.iter_fill_eq {d n:ℕ}{c:ℂ}(R:MarkedReturnData d n c)(hd:2≤d)(hn:0<n)(j:ℕ):
    littleFill (R.shrinkIter hd hn j).L=littleFill R.L:=by
  induction j with
  | zero => rfl
  | succ j ih => exact ((R.shrinkIter hd hn j).shrink_fill_eq hd hn).trans ih

lemma MarkedReturnData.iter_finite_orbit {d n:ℕ}{c:ℂ}(R:MarkedReturnData d n c)(hd:2≤d)(hn:0<n)(j:ℕ):
    ∀ z ∈ (R.shrinkIter hd hn j).L.U, ∀ k ≤ j, ((criticalIter d c)^[n])^[k] z∈R.L.U:=by
  induction j with
  | zero =>
    intro z hz k hk
    have hk0 : k = 0 := by omega
    subst k
    simpa [MarkedReturnData.shrinkIter] using hz
  | succ j ih => 
    intro z hz k hk
    change z∈(R.shrinkIter hd hn j).L.U∩((criticalIter d c)^[n])⁻¹' (R.shrinkIter hd hn j).L.U at hz
    cases k with
    | zero => exact ih z hz.1 0 (by omega)
    | succ k => 
      rw [iterate_succ_apply]
      exact ih _ hz.2 k (by omega)

lemma MarkedReturnData.iter_closed_inter_eq {d n:ℕ}{c:ℂ}(R:MarkedReturnData d n c)(hd:2≤d)(hn:0<n):
    (⋂ j:ℕ,closure (R.shrinkIter hd hn j).L.U)=littleFill R.L:=by
  ext z
  constructor
  · intro hz
    rw [littleFill_eq_closed]
    refine mem_iInter.2 ?_
    intro k
    have h:=R.iter_finite_orbit hd hn k
    have hs:((criticalIter d c)^[n])^[k] '' (R.shrinkIter hd hn k).L.U⊆R.L.U:=by
      rintro _ ⟨w,hw,rfl⟩;exact h w hw k le_rfl
    have hz':z∈closure (R.shrinkIter hd hn k).L.U:=mem_iInter.1 hz k
    exact closure_mono hs (image_closure_subset_closure_image ((return_continuous d c n).iterate k) ⟨z,hz',rfl⟩)
  · intro hz
    refine mem_iInter.2 fun j=>subset_closure (littleFill_subset_U (R.shrinkIter hd hn j).L ?_)
    rwa [R.iter_fill_eq hd hn j]

/-- Arbitrarily small genuine nested polynomial-like collars of the
same actual marked little fill, inside any prescribed open neighborhood.
The final target has compact closure in that neighborhood. -/
theorem actual_little_return_shrink_into_open {d n:ℕ}{c:ℂ}(hd:2≤d)(hn:0<n)
    (R:MarkedReturnData d n c){O:Set ℂ}(hO:IsOpen O)(hInc:littleFill R.L⊆O):
    ∃ R':MarkedReturnData d n c,littleFill R'.L=littleFill R.L∧
      IsCompact (closure R'.L.V)∧closure R'.L.V⊆O:=by
  let T:ℕ→Set ℂ:=fun j=>closure (R.shrinkIter hd hn j).L.U
  have hNest:∀j,T (j+1)⊆T j:=fun j=>closure_mono inter_subset_left
  have hAnti:Antitone T:=antitone_nat_of_succ_le hNest
  have hComp:∀j,IsCompact (T j):=fun j=>(R.shrinkIter hd hn j).L.compactClosure
  have hEq:(⋂j,T j)=littleFill R.L:=R.iter_closed_inter_eq hd hn
  have hDis:Disjoint (T 0\O) (⋂j,T j):=by
    rw [hEq]
    exact disjoint_left.2 fun z hz hz'=>hz.2 (hInc hz')
  obtain ⟨N,hN⟩:=((hComp 0).diff hO).elim_directed_family_closed T (fun j=>(hComp j).isClosed) hDis hAnti.directed_ge
  have hT:N≥0:=Nat.zero_le N
  have hs:T N⊆O:=by
    intro z hz
    by_contra h
    exact disjoint_left.1 hN ⟨hAnti hT hz,h⟩ hz
  let R':=R.shrinkIter hd hn (N+1)
  exact ⟨R',R.iter_fill_eq hd hn (N+1),hComp N,hs⟩
end GeneralMultibrot.ActualGRLocalReturnShrink
