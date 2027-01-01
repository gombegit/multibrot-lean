/- For the same actual proper return fill, boundary invariance and
closed postcritical interior follow directly from the orbit condition
and finite attracting-phase convergence. No expansion hypothesis. -/
module
public import GeneralMultibrot.ActualPrimitiveHyperbolicBoundaryNull

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
namespace GeneralMultibrot.ActualPrimitiveHyperbolicOrbitBoundaryInput
set_option maxHeartbeats 1800000

theorem actual_orbit_fill_frontier_invariant {F:ℂ→ℂ}{K U:Set ℂ}
    (hK:IsClosed K)(hU:IsOpen U)(hF:ContinuousOn F U)
    (hChar:∀z:ℂ,z∈K↔∀j:ℕ,F^[j] z∈U):
    MapsTo F (frontier K) (frontier K):=by
  intro z hz
  have hzK:z∈K:=by rw[←hK.closure_eq];exact frontier_subset_closure hz
  have hzU:z∈U:=by simpa using (hChar z).1 hzK 0
  have hFz:F z∈K:=(hChar (F z)).2 (fun j=>by
    rw[←Function.iterate_succ_apply];exact (hChar z).1 hzK (j+1))
  refine ⟨subset_closure hFz,?_⟩
  intro hI
  have hLocal:∀ᶠ w in 𝓝 z,w∈U∧F w∈interior K:=
    (hU.eventually_mem hzU).and
      (((hF z hzU).continuousAt (hU.mem_nhds hzU)).tendsto.eventually (isOpen_interior.mem_nhds hI))
  have hKLoc:K∈𝓝 z:=hLocal.mono fun w hw=>(hChar w).2 (fun j=>by
    cases j with
    | zero=>simpa using hw.1
    | succ j=>rw[Function.iterate_succ_apply];exact (hChar (F w)).1 (interior_subset hw.2) j)
  exact hz.2 (mem_interior_iff_mem_nhds.2 hKLoc)

/-- Each finite residue class of one actual orbit converges to a
marked interior attracting-cycle point. Hence the closure of the
whole orbit remains inside that interior. -/
theorem actual_postcritical_closure_in_interior {F:ℂ→ℂ}{K:Set ℂ}
    {m:ℕ}(hm:0<m){p:Fin m→ℂ}
    (hInside:∀j:ℕ,F^[j] 0∈interior K)
    (hp:∀i:Fin m,p i∈interior K)
    (hLim:∀i:Fin m,Tendsto (fun n:ℕ=>F^[m*n+i.val] 0) atTop (𝓝 (p i))):
    closure (range (fun j:ℕ=>F^[j] 0))⊆interior K:=by
  let A(i:Fin m):Set ℂ:=range (fun n:ℕ=>F^[m*n+i.val] 0)∪{p i}
  have hAc:∀i:Fin m,IsClosed (A i):=by
    intro i
    have he:insert (p i) (range (fun n:ℕ=>F^[m*n+i.val] 0))=A i:=by ext z;simp[A]
    rw[←he]
    exact (hLim i).isCompact_insert_range.isClosed
  have hAI:∀i:Fin m,A i⊆interior K:=by
    intro i z hz
    rcases hz with hz|hz
    · obtain ⟨n,rfl⟩:=hz;exact hInside _
    · simpa only[mem_singleton_iff.1 hz] using hp i
  have hRange:range (fun j:ℕ=>F^[j] 0)⊆⋃i,A i:=by
    rintro z ⟨j,rfl⟩
    let i:Fin m:=⟨j%m,Nat.mod_lt _ hm⟩
    apply mem_iUnion.2
    refine ⟨i,Or.inl ⟨j/m,?_⟩⟩
    have he:m*(j/m)+i.val=j:=by dsimp[i];exact Nat.div_add_mod j m
    exact congrArg (fun n : ℕ => F^[n] 0) he
  exact (closure_minimal hRange (isClosed_iUnion_of_finite hAc)).trans
    (iUnion_subset hAI)

end GeneralMultibrot.ActualPrimitiveHyperbolicOrbitBoundaryInput
